//! Lua byte patterns. Backtracking uses a bounded explicit stack, never Rust recursion.
use crate::vm::Value::{self, Bytes, Int, Nil};
use std::rc::Rc;

type Result<T> = std::result::Result<T, String>;
pub(crate) const MAX_WORK: usize = 8_000_000;
const MAX_OUTPUT: usize = 64 * 1024 * 1024;
const MAX_MATCH_DEPTH: usize = 200;
const MAX_CAPTURES: usize = 32;

#[derive(Clone, Copy)]
enum Capture {
    Open(usize),
    Position(usize),
    Span(usize, usize),
}

struct Hit {
    start: usize,
    end: usize,
    captures: Vec<Capture>,
}

enum Backref {
    Invalid,
    Retry,
    Compare(usize, usize),
}

enum Retry {
    Shorter { min: usize },
    Longer { atom: usize, end: usize },
}

struct Choice {
    retry_depth: usize,
    at: usize,
    resume: usize,
    retry: Retry,
    captures: Vec<Capture>,
}

fn class(b: u8, code: u8) -> bool {
    let positive = match code.to_ascii_lowercase() {
        b'a' => b.is_ascii_alphabetic(),
        b'c' => b.is_ascii_control(),
        b'd' => b.is_ascii_digit(),
        b'g' => b.is_ascii_graphic(),
        b'l' => b.is_ascii_lowercase(),
        b'p' => b.is_ascii_punctuation(),
        b's' => matches!(b, b' ' | b'\t'..=b'\r'),
        b'u' => b.is_ascii_uppercase(),
        b'w' => b.is_ascii_alphanumeric(),
        b'x' => b.is_ascii_hexdigit(),
        b'z' => b == 0,
        _ => return code == b,
    };
    positive != code.is_ascii_uppercase()
}

// The first ']' in a set is literal. Escaped ']' never closes the set.
fn set_end(pattern: &[u8], start: usize) -> Result<usize> {
    let mut i = start + 1;
    if pattern.get(i) == Some(&b'^') {
        i += 1;
    }
    while let Some(&b) = pattern.get(i) {
        i += if b == b'%' { 2 } else { 1 };
        if pattern.get(i) == Some(&b']') {
            return Ok(i + 1);
        }
    }
    Err("malformed pattern (missing ']')".into())
}

fn set_contains(b: u8, set: &[u8]) -> bool {
    let inverse = set[1] == b'^';
    let mut items = &set[1 + usize::from(inverse)..set.len() - 1];
    while let Some(&head) = items.first() {
        let (hit, advance) = match items {
            [b'%', code, ..] => (class(b, *code), 2),
            [lo, b'-', hi, ..] => (*lo <= b && b <= *hi, 3),
            _ => (head == b, 1),
        };
        if hit {
            return !inverse;
        }
        items = &items[advance..];
    }
    inverse
}

struct Matcher<'a> {
    source: &'a [u8],
    pattern: &'a [u8],
    work: usize,
}

impl Matcher<'_> {
    fn spend(&mut self, units: usize) -> Result<()> {
        self.work = self.work.checked_sub(units).ok_or("pattern too complex")?;
        Ok(())
    }

    fn accepts(&mut self, at: usize, start: usize, end: usize) -> Result<bool> {
        self.spend(end - start)?;
        let Some(&b) = self.source.get(at) else {
            return Ok(false);
        };
        Ok(match self.pattern[start] {
            b'.' => true,
            b'%' => class(b, self.pattern[start + 1]),
            b'[' => set_contains(b, &self.pattern[start..end]),
            literal => b == literal,
        })
    }

    fn balanced(&mut self, at: usize, left: u8, right: u8) -> Result<Option<usize>> {
        if self.source.get(at) != Some(&left) {
            return Ok(None);
        }
        let mut depth = 1;
        for i in at + 1..self.source.len() {
            self.spend(1)?;
            if self.source[i] == right {
                depth -= 1;
                if depth == 0 {
                    return Ok(Some(i + 1));
                }
            } else if self.source[i] == left {
                depth += 1;
            }
        }
        Ok(None)
    }

    fn attempt(&mut self, start: usize) -> Result<Option<Hit>> {
        let p = self.pattern;
        let s = self.source;
        let mut at = start;
        let mut i = 0;
        let mut captures = Vec::new();
        let mut stack: Vec<Choice> = Vec::new();
        // Lua counts active calls to match(), including the initial
        // call and capture boundaries. Tail transitions cost no depth.
        let mut depth = 1;
        'scan: loop {
            debug_assert!(stack.len() < depth);
            if depth > MAX_MATCH_DEPTH {
                return Err("pattern too complex".into());
            }
            self.spend(1)?;
            let Some(&b) = p.get(i) else {
                return Ok(Some(Hit {
                    start,
                    end: at,
                    captures,
                }));
            };
            match b {
                b'(' => {
                    if captures.len() == MAX_CAPTURES {
                        return Err("too many captures".into());
                    }
                    depth += 1;
                    if p.get(i + 1) == Some(&b')') {
                        captures.push(Capture::Position(at));
                        i += 2;
                    } else {
                        captures.push(Capture::Open(at));
                        i += 1;
                    }
                    continue;
                }
                b')' => {
                    let Some(slot) = captures
                        .iter_mut()
                        .rev()
                        .find(|c| matches!(c, Capture::Open(_)))
                    else {
                        return Err("invalid pattern capture".into());
                    };
                    depth += 1;
                    if let Capture::Open(begin) = *slot {
                        *slot = Capture::Span(begin, at);
                    }
                    i += 1;
                    continue;
                }
                b'$' if i + 1 == p.len() => {
                    if at == s.len() {
                        i += 1;
                        continue;
                    }
                }
                b'%' if p.get(i + 1) == Some(&b'b') => {
                    let pair = p
                        .get(i + 2..i + 4)
                        .ok_or("malformed pattern (missing arguments to '%b')")?;
                    if let Some(next) = self.balanced(at, pair[0], pair[1])? {
                        at = next;
                        i += 4;
                        continue;
                    }
                }
                b'%' if p.get(i + 1) == Some(&b'f') => {
                    if p.get(i + 2) != Some(&b'[') {
                        return Err("missing '[' after '%f' in pattern".into());
                    }
                    let end = set_end(p, i + 2)?;
                    self.spend(end - i)?;
                    let set = &p[i + 2..end];
                    let prev = if at == 0 { 0 } else { s[at - 1] };
                    let next = s.get(at).copied().unwrap_or(0);
                    if !set_contains(prev, set) && set_contains(next, set) {
                        i = end;
                        continue;
                    }
                }
                b'%' if p.get(i + 1).is_some_and(u8::is_ascii_digit) => {
                    let number = usize::from(p[i + 1] - b'0');
                    match backreference(&captures, number) {
                        Backref::Compare(a, z) => {
                            self.spend(z - a)?;
                            if s[at..].starts_with(&s[a..z]) {
                                at += z - a;
                                i += 2;
                                continue;
                            }
                        }
                        // A position is a finished capture, but no string
                        // can match it. Retry an earlier choice as usual.
                        Backref::Retry => {}
                        Backref::Invalid => {
                            return Err(format!("invalid capture index %{number}"));
                        }
                    }
                }
                _ => {
                    let end = match b {
                        b'[' => set_end(p, i)?,
                        b'%' if i + 1 == p.len() => {
                            return Err("malformed pattern (ends with '%')".into());
                        }
                        b'%' => i + 2,
                        _ => i + 1,
                    };
                    match p.get(end) {
                        Some(b'-') => {
                            if self.accepts(at, i, end)? {
                                depth += 1;
                                stack.push(Choice {
                                    retry_depth: depth,
                                    at,
                                    resume: end + 1,
                                    retry: Retry::Longer { atom: i, end },
                                    captures: captures.clone(),
                                });
                            }
                            i = end + 1;
                        }
                        Some(quantifier @ (b'+' | b'*' | b'?')) => {
                            let begin = at;
                            while self.accepts(at, i, end)? {
                                at += 1;
                                if *quantifier == b'?' {
                                    break;
                                }
                            }
                            let min = begin + usize::from(*quantifier == b'+');
                            if at >= min {
                                if at > begin {
                                    // Even an exact single '+' match calls
                                    // the suffix with one more active level.
                                    depth += 1;
                                }
                                if at > min {
                                    stack.push(Choice {
                                        // '?' retries the empty alternative
                                        // by a tail transition in its caller.
                                        retry_depth: retry_level(depth, *quantifier == b'?'),
                                        at,
                                        resume: end + 1,
                                        retry: Retry::Shorter { min },
                                        captures: captures.clone(),
                                    });
                                }
                                i = end + 1;
                            }
                        }
                        _ if self.accepts(at, i, end)? => {
                            i = end;
                            at += 1;
                        }
                        _ => {}
                    }
                    if i >= end {
                        continue;
                    }
                }
            }
            while let Some(frame) = stack.last_mut() {
                let possible = match frame.retry {
                    Retry::Shorter { min } if frame.at > min => {
                        frame.at -= 1;
                        true
                    }
                    Retry::Longer { atom, end } if self.accepts(frame.at, atom, end)? => {
                        frame.at += 1;
                        true
                    }
                    _ => false,
                };
                if possible {
                    at = frame.at;
                    i = frame.resume;
                    captures.clone_from(&frame.captures);
                    depth = frame.retry_depth;
                    if matches!(frame.retry, Retry::Shorter { min } if at == min) {
                        stack.pop();
                    }
                    debug_assert!(stack.len() < depth);
                    continue 'scan;
                }
                stack.pop();
            }
            return Ok(None);
        }
    }
}

fn extend(out: &mut Vec<u8>, value: &[u8]) -> Result<()> {
    if value.len() > MAX_OUTPUT - out.len() {
        return Err("pattern result too large".into());
    }
    out.extend_from_slice(value);
    Ok(())
}

fn retry_level(depth: usize, optional: bool) -> usize {
    if optional { depth - 1 } else { depth }
}

fn backreference(captures: &[Capture], number: usize) -> Backref {
    if number == 0 || number > captures.len() {
        return Backref::Invalid;
    }
    match captures[number - 1] {
        Capture::Open(_) => Backref::Invalid,
        Capture::Position(_) => Backref::Retry,
        Capture::Span(a, b) => Backref::Compare(a, b),
    }
}

fn capture_at(hit: &Hit, index: usize) -> Option<Capture> {
    if index == 0 || (index == 1 && hit.captures.is_empty()) {
        Some(Capture::Span(hit.start, hit.end))
    } else if index <= hit.captures.len() {
        Some(hit.captures[index - 1])
    } else {
        None
    }
}

fn capture_count(len: usize, find: bool, first_only: bool) -> usize {
    if first_only || (len == 0 && !find) {
        1
    } else {
        len
    }
}

fn pattern_position(at: usize) -> i64 {
    at as i64 + 1
}

fn capture_remaining(remaining: usize, start: usize, end: usize) -> Option<usize> {
    remaining.checked_sub(end - start)
}

impl Hit {
    fn capture(&self, index: usize) -> Result<Capture> {
        capture_at(self, index).ok_or_else(|| format!("invalid capture index %{index}"))
    }

    fn results_with_prefix(
        &self,
        s: &[u8],
        find: bool,
        result: &mut Vec<Value>,
        first_only: bool,
    ) -> Result<Vec<Value>> {
        if find {
            result.push(Int(pattern_position(self.start)));
            result.push(Int(self.end as i64));
        }
        let mut remaining = MAX_OUTPUT;
        // A replacement table uses just the first capture as its key.
        // Any unfinished capture after it must stay unobserved.
        let count = capture_count(self.captures.len(), find, first_only);
        for i in 1..=count {
            result.push(match self.capture(i)? {
                Capture::Position(at) => Int(pattern_position(at)),
                Capture::Span(a, b) => {
                    remaining =
                        capture_remaining(remaining, a, b).ok_or("pattern result too large")?;
                    Value::bytes(s[a..b].to_vec())
                }
                Capture::Open(_) => return Err("unfinished capture".into()),
            });
        }
        Ok(std::mem::take(result))
    }

    fn replace(
        &self,
        out: &mut Vec<u8>,
        source: &[u8],
        replacement: &[u8],
        position: &mut impl FnMut(usize, usize, &[u8]) -> Result<()>,
    ) -> Result<()> {
        let mut bytes = replacement.iter();
        while let Some(&b) = bytes.next() {
            if b != b'%' {
                extend(out, &[b])?;
                continue;
            }
            match bytes.next() {
                Some(b'%') => extend(out, b"%")?,
                Some(n @ b'0'..=b'9') => match self.capture(usize::from(*n - b'0'))? {
                    Capture::Span(a, b) => extend(out, &source[a..b])?,
                    Capture::Position(at) => {
                        let text = (at + 1).to_string();
                        position(out.len(), at + 1, text.as_bytes())?;
                        extend(out, text.as_bytes())?;
                    }
                    Capture::Open(_) => return Err("unfinished capture".into()),
                },
                _ => return Err("invalid use of '%' in replacement string".into()),
            }
        }
        Ok(())
    }
}

#[cfg(test)]
fn search(
    s: &[u8],
    p: &[u8],
    start: usize,
    find: bool,
    plain: bool,
    work: usize,
) -> Result<Vec<Value>> {
    search_with_prefix(s, p, start, find, plain, work, &mut Vec::new())
}

// Leave already pushed positions and captures in the caller's prefix
// if a subsequent capture is unfinished.
pub(crate) fn search_with_prefix(
    s: &[u8],
    p: &[u8],
    start: usize,
    find: bool,
    plain: bool,
    work: usize,
    prefix: &mut Vec<Value>,
) -> Result<Vec<Value>> {
    if start > s.len() {
        return Ok(vec![Nil]);
    }
    if find && (plain || !p.iter().any(|b| b"^$*+?.([%-".contains(b))) {
        let mut budget = work;
        for at in start..=s.len() {
            if s.len() - at < p.len() {
                break;
            }
            if p.is_empty() || s.get(at) == p.first() {
                budget = budget
                    .checked_sub(p.len())
                    .ok_or("plain search too complex")?;
                if s[at..].starts_with(p) {
                    return Ok(vec![Int(at as i64 + 1), Int((at + p.len()) as i64)]);
                }
            }
        }
        return Ok(vec![Nil]);
    }
    let anchored = p.starts_with(b"^");
    let mut matcher = Matcher {
        source: s,
        pattern: &p[usize::from(anchored)..],
        work,
    };
    for pos in start..=s.len() {
        if let Some(hit) = matcher.attempt(pos)? {
            return hit.results_with_prefix(s, find, prefix, false);
        }
        if anchored {
            break;
        }
    }
    Ok(vec![Nil])
}

/// Return a Lua iterator with a private cursor. A match may start exactly
/// where its predecessor ended, but may not end at that same position.
pub(crate) fn gmatch(
    source: impl AsRef<Vec<u8>>,
    pattern: impl AsRef<Vec<u8>>,
    start: usize,
    work: usize,
) -> impl Fn(&[Value]) -> Result<Vec<Value>> {
    let next = gmatch_with_prefix(source, pattern, start, work);
    move |_| next(&mut Vec::new())
}

pub(crate) fn gmatch_with_prefix(
    source: impl AsRef<Vec<u8>>,
    pattern: impl AsRef<Vec<u8>>,
    start: usize,
    work: usize,
) -> impl Fn(&mut Vec<Value>) -> Result<Vec<Value>> {
    use std::cell::Cell;

    let cursor = Cell::new(Some(start));
    let last_end = Cell::new(None);
    move |prefix: &mut Vec<Value>| {
        let source = source.as_ref();
        let pattern = pattern.as_ref();
        let Some(from) = cursor.get() else {
            return Ok(Vec::new());
        };
        // A leading '^' is literal in gmatch. Each invocation receives a
        // fresh work budget; the VM also accounts for the iterator call.
        let mut matcher = Matcher {
            source,
            pattern,
            work,
        };
        for pos in from..=source.len() {
            if let Some(hit) = matcher.attempt(pos)?
                && last_end.get() != Some(hit.end)
            {
                // gmatch commits the cursor before pushing captures.
                // Retrying after an unfinished capture must make progress.
                cursor.set(Some(hit.end));
                last_end.set(Some(hit.end));
                return hit.results_with_prefix(source, false, prefix, false);
            }
        }
        cursor.set(None);
        Ok(Vec::new())
    }
}

#[cfg(test)]
fn gsub(s: &[u8], p: &[u8], replacement: &[u8], limit: usize) -> Result<Vec<Value>> {
    gsub_shared(Rc::new(s.to_vec()), p, replacement, limit, MAX_WORK)
}

pub(crate) fn gsub_shared(
    s: Rc<Vec<u8>>,
    p: &[u8],
    replacement: &[u8],
    limit: usize,
    work: usize,
) -> Result<Vec<Value>> {
    gsub_template(
        s,
        p,
        replacement,
        &mut Substitution::new(limit, work),
        || Ok(()),
        |_, _, _| Ok(()),
    )
    .map(|(values, _)| values)
}

// Keep the matcher position and output between replacement calls.
pub(crate) struct Substitution {
    limit: usize,
    pub prefix: Vec<u8>,
    pos: usize,
    previous: Option<usize>,
    count: usize,
    changed: bool,
    work: usize,
}

impl Substitution {
    pub fn new(limit: usize, work: usize) -> Self {
        Self {
            limit,
            prefix: Vec::new(),
            pos: 0,
            previous: None,
            count: 0,
            changed: false,
            work,
        }
    }

    fn next(&mut self, s: &[u8], p: &[u8], template_cost: usize) -> Result<Option<Hit>> {
        let anchored = p.starts_with(b"^");
        let mut matcher = Matcher {
            source: s,
            pattern: &p[usize::from(anchored)..],
            work: self.work,
        };
        while self.count < self.limit && (!anchored || self.count == 0 && self.pos == 0) {
            if let Some(hit) = matcher
                .attempt(self.pos)?
                .filter(|hit| Some(hit.end) != self.previous)
            {
                matcher.spend(template_cost)?;
                self.work = matcher.work;
                self.count += 1;
                self.pos = hit.end;
                self.previous = Some(self.pos);
                return Ok(Some(hit));
            }
            if let Some(byte) = s.get(self.pos) {
                extend(&mut self.prefix, &[*byte])?;
                self.pos += 1;
            } else {
                break;
            }
        }
        Ok(None)
    }

    pub fn next_callback(
        &mut self,
        s: &[u8],
        p: &[u8],
        first_only: bool,
        failed: &mut Option<Vec<Value>>,
    ) -> Result<Option<(std::ops::Range<usize>, Vec<Value>)>> {
        let Some(hit) = self.next(s, p, 0)? else {
            return Ok(None);
        };
        let mut prefix = Vec::new();
        let captures = hit
            .results_with_prefix(s, false, &mut prefix, first_only)
            .inspect_err(|_| *failed = Some(prefix))?;
        Ok(Some((hit.start..hit.end, captures)))
    }

    // Callback results are literal and never undergo '%' expansion.
    pub fn replace_callback(&mut self, matched: &[u8], result: Value) -> Result<()> {
        match result {
            Nil | Value::Bool(false) => return extend(&mut self.prefix, matched),
            Bytes(bytes) => extend(&mut self.prefix, &bytes),
            Int(_) | Value::Float(_) => extend(&mut self.prefix, &crate::ops::render(&result)),
            other => Err(format!(
                "invalid replacement value (a {})",
                crate::stdlib::type_name(&other)
            )),
        }?;
        self.changed = true;
        Ok(())
    }

    pub fn finish(&mut self, s: &Rc<Vec<u8>>) -> Result<(Vec<Value>, Option<usize>)> {
        // Some(0) discards an empty buffer, distinct from a changed empty result.
        let (value, discarded) = if self.changed {
            extend(&mut self.prefix, &s[self.pos..])?;
            (Value::bytes(std::mem::take(&mut self.prefix)), None)
        } else {
            (Bytes(s.clone()), Some(self.prefix.len()))
        };
        Ok((vec![value, Int(self.count as i64)], discarded))
    }
}

// A numeric template becomes a Lua string only at the first match.
// Count its work exactly like a literal replacement on every match.
pub(crate) fn gsub_template(
    s: Rc<Vec<u8>>,
    p: &[u8],
    replacement: &[u8],
    buffer: &mut Substitution,
    on_first: impl FnOnce() -> Result<()>,
    mut position: impl FnMut(usize, usize, &[u8]) -> Result<()>,
) -> Result<(Vec<Value>, Option<usize>)> {
    let mut first = Some(on_first);
    while let Some(hit) = buffer.next(&s, p, replacement.len())? {
        if let Some(publish) = first.take() {
            publish()?;
        }
        hit.replace(&mut buffer.prefix, &s, replacement, &mut position)?;
        buffer.changed = true;
    }
    buffer.finish(&s)
}

pub(crate) fn gsub_shared_with(
    s: Rc<Vec<u8>>,
    p: &[u8],
    buffer: &mut Substitution,
    first_only: bool,
    failed: &mut Option<Vec<Value>>,
    mut replace: impl FnMut(Vec<Value>, usize) -> Result<Value>,
) -> Result<(Vec<Value>, Option<usize>)> {
    while let Some((matched, captures)) = buffer.next_callback(&s, p, first_only, failed)? {
        let result = replace(captures, buffer.prefix.len())?;
        buffer.replace_callback(&s[matched], result)?;
    }
    buffer.finish(&s)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn greedy_lazy_and_backreferences() -> Result<()> {
        assert_eq!(
            search(b"abcabc", b"^(%a+)%1$", 0, false, false, MAX_WORK)?,
            vec![Value::bytes(b"abc".to_vec())]
        );
        assert_eq!(
            search(b"axbxc", b"()a.-x()", 0, false, false, MAX_WORK)?,
            vec![Int(1), Int(3)]
        );
        assert_eq!(
            search(b"abc", b"^a?ab[c-z]$", 0, true, false, MAX_WORK)?,
            vec![Int(1), Int(3)]
        );
        Ok(())
    }

    #[test]
    fn frontiers_balance_and_plain() -> Result<()> {
        assert_eq!(
            search(b"1hello!", b"%f[%a]%w+%f[%A]", 0, true, false, MAX_WORK)?,
            vec![Int(2), Int(6)]
        );
        assert_eq!(
            search(b"foo(a(b)c)", b"%b()", 0, true, false, MAX_WORK)?,
            vec![Int(4), Int(10)]
        );
        assert_eq!(
            search(b"foo.*", b".*", 0, true, true, MAX_WORK)?,
            vec![Int(4), Int(5)]
        );
        Ok(())
    }

    #[test]
    fn whole_match_alias_and_empty_position() {
        let mut hit = Hit {
            start: 2,
            end: 2,
            captures: vec![],
        };
        for i in [0, 1] {
            assert!(matches!(capture_at(&hit, i), Some(Capture::Span(2, 2))));
        }
        assert!(capture_at(&hit, usize::MAX).is_none());
        assert_eq!(capture_count(0, true, false), 0);
        assert_eq!(capture_count(0, false, false), 1);
        hit.captures.push(Capture::Position(2));
        assert!(matches!(capture_at(&hit, 0), Some(Capture::Span(2, 2))));
        assert!(matches!(capture_at(&hit, 1), Some(Capture::Position(2))));
        assert!(capture_at(&hit, 2).is_none());
        assert_eq!(pattern_position(2), 3);
        assert_eq!(capture_remaining(0, 2, 2), Some(0));
        assert_eq!(capture_remaining(0, 1, 2), None);
    }

    #[test]
    fn unfinished_captures_fail_only_when_read() -> Result<()> {
        let pattern = b"(ab)(";
        assert_eq!(
            gsub(b"abcd", pattern, b"%1:%0", 1)?,
            vec![Value::bytes(b"ab:abcd".to_vec()), Int(1)]
        );
        assert_eq!(
            gsub(b"abcd", pattern, b"%2", 1).unwrap_err(),
            "unfinished capture"
        );
        let mut prefix = Vec::new();
        let found = search_with_prefix(b"abcd", pattern, 0, true, false, MAX_WORK, &mut prefix);
        assert_eq!(found.unwrap_err(), "unfinished capture");
        assert_eq!(prefix, vec![Int(1), Int(2), Value::bytes(b"ab".to_vec())]);

        let next = gmatch_with_prefix(
            Rc::new(b"abab".to_vec()),
            Rc::new(pattern.to_vec()),
            0,
            MAX_WORK,
        );
        for _ in 0..2 {
            prefix.clear();
            assert_eq!(next(&mut prefix).unwrap_err(), "unfinished capture");
            assert_eq!(prefix, vec![Value::bytes(b"ab".to_vec())]);
        }
        assert!(next(&mut Vec::new())?.is_empty());
        Ok(())
    }

    #[test]
    fn replacements_progress_after_empty_match() -> Result<()> {
        assert_eq!(
            gsub(b"ab", b"", b"-", 5)?,
            vec![Value::bytes(b"-a-b-".to_vec()), Int(3)]
        );
        assert_eq!(
            gsub(b"3:4", b"(%d)", b"[%1]", 1)?,
            vec![Value::bytes(b"[3]:4".to_vec()), Int(1)]
        );
        assert!(gsub(b"", b"[", b"foo", 5).is_err());
        Ok(())
    }
}
