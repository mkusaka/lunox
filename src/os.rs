//! Opt-in clock and calendar functions. The portable local timezone is UTC.
//! The C locale is fixed and no process or environment access is provided.
use super::{Key, Lua, Result, Value, Values, at, bytes};
use crate::stdlib::{integer, option_name};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

/// A guest requested termination. The embedding application chooses whether
/// to stop, reuse the state or run finalizers with Lua::close.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExitRequest {
    pub status: i64,
    pub close: bool,
}

const DAY: i64 = 86400;
const MONTHS: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];
const WEEKDAYS: [&str; 7] = [
    "Sunday",
    "Monday",
    "Tuesday",
    "Wednesday",
    "Thursday",
    "Friday",
    "Saturday",
];
const RANGE: &str = "time result cannot be represented in this installation";

fn now() -> Result<i64> {
    let secs = match SystemTime::now().duration_since(UNIX_EPOCH) {
        Ok(t) => i128::from(t.as_secs()),
        Err(e) => {
            -i128::from(e.duration().as_secs()) - i128::from(e.duration().subsec_nanos() != 0)
        }
    };
    i64::try_from(secs).map_err(|_| RANGE.into())
}

// Days from 1970-01-01 to January 1 in the proleptic Gregorian calendar.
fn january(year: i64) -> i64 {
    let y = year - 1;
    365 * y + y.div_euclid(4) - y.div_euclid(100) + y.div_euclid(400) - 719162
}

fn month_lengths(year: i64) -> [i64; 12] {
    [
        31,
        28 + i64::from(january(year + 1) - january(year) == 366),
        31,
        30,
        31,
        30,
        31,
        31,
        30,
        31,
        30,
        31,
    ]
}

// GNU strftime forms a signed 32-bit calendar year from tm_year.
// The date table and %y instead keep the original year. Narrow only
// at the two display boundaries, never during timestamp arithmetic.
fn display_year(year: i64) -> i64 {
    if cfg!(all(target_os = "linux", target_env = "gnu")) {
        i64::from(year as i32)
    } else {
        year
    }
}

struct Date {
    year: i64,
    month: i64,
    day: i64,
    hour: i64,
    min: i64,
    sec: i64,
    yday: i64,
    weekday: i64,
}

impl Date {
    fn from_time(time: i64) -> Result<Self> {
        let days = time.div_euclid(DAY);
        // Gregorian years repeat every 146097 days. The estimate differs
        // by at most one year, including for dates before the epoch.
        let mut year = 1970 + (days * 400).div_euclid(146097);
        if days < january(year) {
            year -= 1;
        } else if days >= january(year + 1) {
            year += 1;
        }
        i32::try_from(year - 1900).map_err(|_| RANGE)?;
        let yday = days - january(year) + 1;
        let mut day = yday;
        let mut month = 1;
        for length in month_lengths(year) {
            if day <= length {
                break;
            }
            day -= length;
            month += 1;
        }
        let seconds = time.rem_euclid(DAY);
        Ok(Self {
            year,
            month,
            day,
            hour: seconds / 3600,
            min: seconds / 60 % 60,
            sec: seconds % 60,
            yday,
            weekday: (days + 4).rem_euclid(7),
        })
    }

    fn write_table(&self, vm: &mut Lua, table: &mut Value, _args: &[Value]) -> Result<()> {
        for (name, value) in [
            ("year", Value::Int(self.year)),
            ("month", Value::Int(self.month)),
            ("day", Value::Int(self.day)),
            ("hour", Value::Int(self.hour)),
            ("min", Value::Int(self.min)),
            ("sec", Value::Int(self.sec)),
            ("yday", Value::Int(self.yday)),
            ("wday", Value::Int(self.weekday + 1)),
            ("isdst", Value::Bool(false)),
        ] {
            let key = bytes(name);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if vm.peer.is_some() {
                // lua_setfield pushes its key only after interning it.
                vm.host_error_part(&key, || {
                    _args
                        .iter()
                        .cloned()
                        .chain([table.clone(), value.clone()])
                        .collect()
                })?;
            }
            let operation = vm.assign_op(table.clone(), key.clone(), value.clone());
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if vm.peer.is_some()
                && operation.is_err()
                && let Some(anchor) = vm.slow_set_anchor(table)
            {
                vm.host_error_frame(|| {
                    _args
                        .iter()
                        .cloned()
                        .chain([table.clone(), value.clone(), key.clone(), anchor])
                        .collect()
                })?;
            }
            vm.calendar_operation(table, key, Some(value), operation?)?;
        }
        Ok(())
    }

    // On failure checkoption quotes the entire remaining conversion
    // as a C string, starting immediately after the offending percent.
    fn format<'a>(
        &self,
        mut format: &'a [u8],
        utc: bool,
    ) -> std::result::Result<(Vec<u8>, usize), &'a [u8]> {
        let Self {
            year,
            month: m,
            day: d,
            hour: h,
            min,
            sec: s,
            yday: j,
            weekday: w,
        } = *self;
        let weekday = WEEKDAYS[w as usize];
        let month = MONTHS[m as usize - 1];
        let hour = (h + 11) % 12 + 1;
        let period = if h < 12 { "AM" } else { "PM" };
        let monday = (w + 6) % 7;
        let y = display_year(year);
        // The Thursday of the ISO week determines its year and week number.
        let thursday = january(y) + j - 1 + 3 - monday;
        let iso = if thursday < january(y) {
            y - 1
        } else if thursday >= january(y + 1) {
            y + 1
        } else {
            y
        };
        let week = (thursday - january(iso)) / 7 + 1;
        let iso = display_year(iso);
        let mut out = Vec::new();
        let mut reserve = 0;
        while let Some((&byte, tail)) = format.split_first() {
            format = tail;
            if byte != b'%' {
                out.push(byte);
                continue;
            }
            // loslib prepares a 250-byte strftime destination at
            // every conversion. The last one is always the largest.
            reserve = out.len() + 250;
            let conversion = format;
            let (&first, tail) = format.split_first().ok_or(conversion)?;
            let mut code = first;
            format = tail;
            if matches!(code, b'E' | b'O') {
                let valid: &[u8] = if code == b'E' {
                    b"cCxXyY"
                } else {
                    b"deHImMSuUVwWy"
                };
                let (&next, tail) = format.split_first().ok_or(conversion)?;
                if !valid.contains(&next) {
                    return Err(conversion);
                }
                format = tail;
                code = next;
            }
            let field = match code {
                b'%' => "%".into(),
                b'a' => weekday[..3].into(),
                b'A' => weekday.into(),
                b'b' | b'h' => month[..3].into(),
                b'B' => month.into(),
                b'c' => format!(
                    "{} {} {d:2} {h:02}:{min:02}:{s:02} {y}",
                    &weekday[..3],
                    &month[..3]
                ),
                b'C' => y.div_euclid(100).to_string(),
                b'd' => format!("{d:02}"),
                b'e' => format!("{d:2}"),
                b'D' | b'x' => format!("{m:02}/{d:02}/{:02}", year.rem_euclid(100)),
                b'F' => format!("{y}-{m:02}-{d:02}"),
                b'g' => format!("{:02}", iso.rem_euclid(100)),
                b'G' => iso.to_string(),
                b'H' => format!("{h:02}"),
                b'I' => format!("{hour:02}"),
                b'j' => format!("{j:03}"),
                b'm' => format!("{m:02}"),
                b'M' => format!("{min:02}"),
                b'n' => "\n".into(),
                b't' => "\t".into(),
                b'p' => period.into(),
                b'r' => format!("{hour:02}:{min:02}:{s:02} {period}"),
                b'R' => format!("{h:02}:{min:02}"),
                b'S' => format!("{s:02}"),
                b'T' | b'X' => format!("{h:02}:{min:02}:{s:02}"),
                b'u' => (monday + 1).to_string(),
                b'w' => w.to_string(),
                b'U' => format!("{:02}", (j + 6 - w) / 7),
                b'V' => format!("{week:02}"),
                b'W' => format!("{:02}", (j + 6 - monday) / 7),
                b'y' => format!("{:02}", year.rem_euclid(100)),
                b'Y' => y.to_string(),
                b'z' => "+0000".into(),
                b'Z' => if utc { "GMT" } else { "UTC" }.into(),
                _ => return Err(conversion),
            };
            out.extend_from_slice(field.as_bytes());
        }
        Ok((out, reserve))
    }
}

impl Lua {
    /// Inspect the guest termination request without resuming execution.
    pub fn exit_request(&self) -> Option<ExitRequest> {
        self.exit_request
    }

    /// Acknowledge a guest exit. Execution stays suspended until acknowledged.
    pub fn take_exit_request(&mut self) -> Option<ExitRequest> {
        self.exit_request.take()
    }

    pub(super) fn check_exit(&self) -> Result<()> {
        if self.exit_request.is_some() {
            Err("guest requested exit".into())
        } else {
            Ok(())
        }
    }
}

const OS_NAMES: &[&str] = &[
    "os.clock",
    "os.exit",
    "os.date",
    "os.time",
    "os.difftime",
    "os.setlocale",
];

fn os_table() -> super::Table {
    let mut table = super::Table::new();
    table.reserve_fields(OS_NAMES.len());
    table.install_natives("os.".len(), OS_NAMES);
    table
}

impl Lua {
    /// Standalone defaults, including the UTC calendar and command errors.
    /// Environment access and filesystem access still require separate opt-in.
    #[inline]
    pub fn new_command() -> Self {
        Self::bootstrap(true)
    }

    #[inline]
    pub(super) fn install_command_defaults(&mut self, factories: &mut super::TableFactories) {
        // The command global and package.loaded factories both refer to this slot.
        // Keep the same table ID and insertion order as a later enable_os.
        let id = super::Builtin::Os.id();
        factories[id] = os_table;
        self.clock_origin = Some(Instant::now());
        self.enable_command_diagnostics();
    }
}

impl Lua {
    /// Install UTC calendar functions and a host-managed os.exit request.
    /// os.clock measures monotonic elapsed seconds since installation.
    /// No shell, environment, locale mutation, or filesystem access is granted.
    pub fn enable_os(&mut self) {
        let (id, refresh) = match self.get_literal(0, b"os") {
            Value::Table(id) => (id, true),
            _ => {
                let id = self.alloc();
                self.tables[id] = super::TableSlot::new(os_table);
                (id, false)
            }
        };
        self.clock_origin = Some(Instant::now());
        for table in [0, self.modules[2]] {
            self.publish_field(table, b"os", Value::Table(id));
        }
        // Existing tables can contain guest changes and extra host entries.
        if refresh {
            for &name in OS_NAMES {
                self.set(id, Key::literal(&name.as_bytes()[3..]), Value::Native(name));
            }
        }
    }

    #[cold]
    fn calendar_failure(&mut self, _args: Values, message: String) -> Result<Values> {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            return self.host_located_error(_args, message.into_bytes());
        }
        Err(self.caller_location(message))
    }

    // A slow getfield leaves its key in the caller. A slow setfield
    // also keeps the value below the key. Only the table survives the
    // operation, and debug.setlocal can redirect subsequent accesses.
    fn calendar_operation(
        &mut self,
        table: &mut Value,
        key: Value,
        value: Option<Value>,
        operation: super::meta::Operation,
    ) -> Result<Value> {
        // The caller is the OS library, so debug.getinfo sees no Lua
        // indexing instruction from which to infer a metamethod name.
        let (function, args) = match operation {
            super::meta::Operation::Ready(result) => return Ok(result),
            super::meta::Operation::Call(function, args, _) => (function, args),
        };
        let Some(frame) = self.debug_state.locals.last() else {
            return Ok(at(&self.native_subcall(function, args)?, 0));
        };
        let base = frame.bindings.len();
        self.debug_state
            .retain_native(std::iter::once(table.clone()).chain(value).chain([key]));
        let frame = self.debug_state.locals.last().unwrap();
        frame.root_for_hook(&mut self.roots);
        let target = frame.bindings[base].1.clone();
        let result = at(&self.native_subcall(function, args)?, 0);
        *table = target.borrow().clone();
        if let Some(frame) = self.debug_state.locals.last_mut() {
            std::rc::Rc::make_mut(&mut frame.bindings).truncate(base);
        }
        Ok(result)
    }

    fn calendar_field(&mut self, table: &mut Value, name: &str) -> Result<Value> {
        let key = bytes(name);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_error_part(&key, || vec![table.clone()])?;
        let operation = self.lookup_op(table.clone(), key.clone())?;
        self.calendar_operation(table, key, None, operation)
    }

    fn time_from_table(&mut self, id: usize) -> Result<Values> {
        // os.time truncates its stack to the table before the first
        // lookup. Field errors retain the fetched value, even nil.
        let mut table = Value::Table(id);
        let mut parts = [0; 6];
        for (slot, (key, default, delta)) in parts.iter_mut().zip([
            ("year", None, 1900),
            ("month", None, 1),
            ("day", None, 0),
            ("hour", Some(12), 0),
            ("min", Some(0), 0),
            ("sec", Some(0), 0),
        ]) {
            let value = self.calendar_field(&mut table, key)?;
            let reason = if value == Value::Nil {
                if let Some(default) = default {
                    *slot = default;
                    continue;
                }
                "missing in date table"
            } else if let Ok(n) = integer(&value) {
                if i32::try_from(n.saturating_sub(delta)).is_ok() {
                    *slot = n;
                    continue;
                }
                "is out-of-bound"
            } else {
                "is not an integer"
            };
            return self.calendar_failure(vec![table, value], format!("field '{key}' {reason}"));
        }
        let [year, month, day, hour, min, sec] = parts;
        let month = month - 1;
        let dst = self.calendar_field(&mut table, "isdst")?;
        let year = year + month.div_euclid(12);
        let days = january(year)
            + month_lengths(year)[..month.rem_euclid(12) as usize]
                .iter()
                .sum::<i64>()
            + day
            - 1;
        let time = days * DAY + (hour - i64::from(super::truth(&dst))) * 3600 + min * 60 + sec;
        let Ok(date) = Date::from_time(time) else {
            return self.calendar_failure(vec![table], RANGE.into());
        };
        date.write_table(self, &mut table, &[])?;
        if time == -1 {
            return self.calendar_failure(vec![table], RANGE.into());
        }
        if self.debug_state.return_slots() {
            self.debug_state.retain_native(std::iter::once(table));
        }
        Ok(vec![Value::Int(time)])
    }

    #[cold]
    fn invalid_date_format(&mut self, _args: Values, detail: Vec<u8>) -> Result<Values> {
        let (body, _loaded) = self.argument_parts("os.date", 1, &detail);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            let mut slots = _args;
            slots.push(self.host_buffer_marker()?);
            let description = Value::bytes(detail);
            self.host_error_part(&description, || slots.clone())?;
            slots.push(description);
            return self.host_argument_frame(slots, None, body, _loaded);
        }
        Err(self.caller_location(self.debug_state.argument_text(body)))
    }

    pub(super) fn os_library(&mut self, name: &str, mut args: Values) -> Result<Values> {
        let start = self.clock_origin.ok_or("time library disabled")?;
        let value = match name {
            "os.clock" => Value::Float(start.elapsed().as_secs_f64()),
            "os.exit" => {
                let status = match args.first() {
                    None | Some(Value::Nil | Value::Bool(true)) => 0,
                    Some(Value::Bool(false)) => 1,
                    Some(code) => match integer(code) {
                        Ok(status) => status,
                        Err(reason) => return self.base_integer_error(name, args, 1, &reason),
                    },
                };
                // A new shutdown starts without an error object. If a
                // closer fails, outer frames inherit its pending value.
                self.pending_error = None;
                self.exit_request = Some(ExitRequest {
                    status,
                    close: args.get(1).is_some_and(super::truth),
                });
                return Err("guest requested exit".into());
            }
            "os.time" => match at(&args, 0) {
                Value::Nil => Value::Int(now()?),
                Value::Table(id) => return self.time_from_table(id),
                _ => return self.base_argument(name, args, 1, Some("table")),
            },
            "os.difftime" => {
                let end = match integer(&at(&args, 0)) {
                    Ok(value) => value,
                    Err(reason) => return self.base_integer_error(name, args, 1, &reason),
                };
                let begin = match integer(&at(&args, 1)) {
                    Ok(value) => value,
                    Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                };
                Value::Float((i128::from(end) - i128::from(begin)) as f64)
            }
            "os.date" => {
                // A numeric format is replaced on the stack before the
                // timestamp is checked. A numeric time keeps its type.
                if self.argument_string(&mut args, 0)?.is_none()
                    && !matches!(args.first(), None | Some(Value::Nil))
                {
                    return self.base_argument(name, args, 1, Some("string"));
                }
                let timestamp = match args.get(1) {
                    None | Some(Value::Nil) => now()?,
                    Some(t) => match integer(t) {
                        Ok(value) => value,
                        Err(reason) => return self.base_integer_error(name, args, 2, &reason),
                    },
                };
                let fmt = match args.first() {
                    Some(Value::Bytes(s)) => s.as_slice(),
                    _ => b"%c",
                };
                let Ok(date) = Date::from_time(timestamp) else {
                    let reason = "date result cannot be represented in this installation";
                    return self.calendar_failure(args, reason.into());
                };
                let utc = fmt.starts_with(b"!");
                let format = &fmt[usize::from(utc)..];
                // Lua compares the table selector as a C string. Ordinary
                // format text retains every byte, including embedded NULs.
                if format == b"*t" || format.starts_with(b"*t\0") {
                    let id = self.guest_table()?;
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if self.peer.is_some() {
                        self.host_create_table(id, 0, 9, &args)?;
                    }
                    let mut table = Value::Table(id);
                    date.write_table(self, &mut table, &args)?;
                    table
                } else {
                    let (text, _reserve) = match date.format(format, utc) {
                        Ok((bytes, reserve)) => (Value::bytes(bytes), reserve),
                        Err(conversion) => {
                            let detail = [
                                b"invalid conversion specifier '%".as_slice(),
                                option_name(conversion),
                                b"'",
                            ]
                            .concat();
                            return self.invalid_date_format(args, detail);
                        }
                    };
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    self.host_reserved_buffer(&text, &args, None, _reserve)?;
                    text
                }
            }
            "os.setlocale" => {
                for index in 0..2 {
                    if self.argument_string(&mut args, index)?.is_none()
                        && !matches!(args.get(index), None | Some(Value::Nil))
                    {
                        return self.base_argument(name, args, index + 1, Some("string"));
                    }
                }
                if let Some(Value::Bytes(cat)) = args.get(1)
                    && !matches!(
                        option_name(cat),
                        b"all" | b"collate" | b"ctype" | b"monetary" | b"numeric" | b"time"
                    )
                {
                    return self.invalid_option(name, args, 2);
                }
                if let Some(Value::Bytes(s)) = args.first()
                    && !matches!(option_name(s), b"C" | b"POSIX" | b"")
                {
                    Value::Nil
                } else {
                    let locale = bytes("C");
                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    self.host_error_part(&locale, || args.clone())?;
                    locale
                }
            }
            _ => return Err("unsupported os function".into()),
        };
        if self.debug_state.return_slots() {
            self.debug_state.retain_native(args.into_iter());
        }
        Ok(vec![value])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clock_and_exit_do_not_enable_environment_or_commands() -> Result<()> {
        let mut vm = Lua::new();
        vm.run(b"assert(os == nil)")?;
        vm.enable_os();
        vm.run(
            br#"
            assert(os == require("os"))
            assert(os.execute == nil and os.getenv == nil and type(os.exit)=="function")
            assert(os.clock() >= 0 and type(os.time()) == "number")
            assert(os.setlocale("C","time") == "C" and os.setlocale(nil) == "C")
            assert(os.setlocale("missing") == nil and not pcall(os.setlocale, "C", "bogus"))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn enabling_os_twice_refreshes_existing_fields_without_replacing_the_table() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_os();
        let Value::Table(id) = vm.get_literal(0, b"os") else {
            panic!("missing os library")
        };
        assert!(super::super::TableSlot::get(&vm.tables[id]).is_none());
        vm.run(b"saved = os; os.time = false; os.custom = 17")?;
        vm.enable_os();
        vm.run(
            br#"
            assert(saved == os and os == package.loaded.os)
            assert(type(os.time) == "function" and os.custom == 17)
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn utc_calendar_and_normalization() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_os();
        vm.run(
            br#"
            local d = {year=1969, month=13, day=1}
            assert(os.time(d)==43200 and d.year==1970 and d.month==1 and d.hour==12)
            assert(d.wday==5 and d.yday==1 and d.isdst==false)
            assert(os.date("!%c %Z %z",0)=="Thu Jan  1 00:00:00 1970 GMT +0000")
            assert(os.date("!%F %T",-1)=="1969-12-31 23:59:59")
            local leap = os.time{year=2000,month=3,day=0,hour=0}
            assert(os.date("!%F %j %a %r",leap)=="2000-02-29 060 Tue 12:00:00 AM")
            assert(os.time(os.date("!*t",leap))==leap)
            assert(os.date("!%G-W%V-%u",1609459200)=="2020-W53-5")
            assert(os.difftime(1,-2)==3 and not pcall(os.difftime,1.5,0))
            assert(not pcall(os.date,"!%s",0))
            assert(not pcall(os.time,{}))
            assert(not pcall(os.date,"!*t",math.maxinteger))
        "#,
        )?;
        Ok(())
    }

    #[test]
    fn utc_boundaries_modifiers_and_nul_selector() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_os();
        vm.run(
            br#"
            assert(os.date("*t\0", 0).year == 1970)
            assert(os.date("!*t\0extra", 0).hour == 0)
            assert(os.date("!*tx", 0) == "*tx")
            assert(os.date("!zero\0%Y", 0) == "zero\0" .. "1970")
            assert(os.date("!%Ex %Oy", 0) == "01/01/70 70")
            for _, n in ipairs{0, 1, 1000, 0x7fffffff, 0x80000000, 2^40} do
                assert(os.time(os.date("!*t", n)) == n)
            end
            local function seconds(s)
                return os.time{year=1970, month=1, day=1, hour=0, sec=s}
            end
            assert(seconds(0x7fffffff) == 0x7fffffff)
            assert(seconds(-0x80000000) == -0x80000000)
            assert(not pcall(seconds, 0x80000000))
            local last = {year=0x7fffffff+1900, month=12, day=31, hour=23, min=59, sec=59}
            local t = os.time(last)
            assert(os.date("!*t", t).year == last.year)
            assert(not pcall(os.date, "%Y", t+1))
            assert(not pcall(os.date, "%Y", 2^60))
            "#,
        )?;
        Ok(())
    }

    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    #[test]
    fn gnu_calendar_year_and_iso_year_cross_independently() -> Result<()> {
        let mut vm = Lua::new();
        vm.enable_os();
        vm.run(
            br#"
            local function check(y,m,d,expected)
                local t = os.time{year=y, month=m, day=d}
                local fields = os.date("!*t",t)
                assert(fields.year == y and os.time(fields) == t)
                assert(os.date("!%F|%C|%y|%G|%g|%V|%j",t) == expected)
            end
            check(2147483647,12,31,"2147483647-12-31|21474836|47|-2147483648|52|01|365")
            check(2147483648,1,1,"-2147483648-01-01|-21474837|48|-2147483648|52|01|001")
            check(2147483701,1,1,"-2147483595-01-01|-21474836|01|-2147483596|04|53|001")
            check(2147483800,12,31,"-2147483496-12-31|-21474835|00|-2147483496|04|53|365")
            check(2147485547,12,31,"-2147481749-12-31|-21474818|47|-2147481748|52|01|365")
            local leap = os.time{year=2147483648,month=2,day=29}
            assert(os.date("!%EY %EC %Oy %D %Ex",leap) ==
                   "-2147483648 -21474837 48 02/29/48 02/29/48")
            assert(os.date("!%c",leap) == "Sat Feb 29 12:00:00 -2147483648")
            "#,
        )?;
        Ok(())
    }

    #[test]
    fn date_conversion_bytes_and_modifier_equivalence() -> Result<()> {
        // Enumerate the C99 option families independently of the Rust
        // match dispatch. In the C locale alternative forms agree with
        // their base conversion. A literal NUL ends neither output nor
        // the diagnostic suffix returned to the caller.
        let date = Date::from_time(-62_162_078_400)?;
        for (prefix, allowed) in [
            ("%", "aAbBcCdDeFgGhHIjmMnprRStTuUVwWxXyYzZ%"),
            ("%E", "cCxXyY"),
            ("%O", "deHImMSuUVwWy"),
        ] {
            for code in 0..=255_u8 {
                let mut input = prefix.as_bytes().to_vec();
                input.push(code);
                input.extend_from_slice(b"\0tail");
                let result = date.format(&input, true);
                if allowed.as_bytes().contains(&code) {
                    let (bytes, reserve) = result.unwrap();
                    assert_eq!(reserve, 250);
                    assert!(bytes.ends_with(b"\0tail"));
                    if prefix != "%" {
                        let base = [b'%', code];
                        let (base_bytes, _) = date.format(&base, true).unwrap();
                        assert_eq!(&bytes[..bytes.len() - 5], base_bytes);
                    }
                } else {
                    assert_eq!(result.unwrap_err(), &input[1..]);
                }
            }
        }
        Ok(())
    }

    #[test]
    fn gregorian_months_and_iso_weeks_across_year_zero() -> Result<()> {
        fn leap(year: i64) -> bool {
            year % 4 == 0 && (year % 100 != 0 || year % 400 == 0)
        }

        // Week 1 contains January 4. Find the Monday on or before it
        // directly from the Unix epoch's Thursday, independently of the
        // formatter's Thursday rule and January day-count calculation.
        fn week_one(jan1: i64) -> i64 {
            let fourth = jan1 + 3;
            fourth - (fourth + 3).rem_euclid(7)
        }

        // January 1 of year -200 is a Wednesday. Walk the months in
        // order instead of computing the year back from each timestamp.
        let mut epoch_day = -792_576_i64;
        let mut weekday = 3;
        let mut long_years = 0;
        for year in -200..200 {
            let jan1 = epoch_day;
            let february = if leap(year) { 29 } else { 28 };
            let months = [31, february, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
            assert_eq!(january(year), jan1);
            assert_eq!(month_lengths(year), months);
            let next = jan1 + 365 + i64::from(leap(year));
            let current = week_one(jan1);
            let following = week_one(next);
            assert!(matches!(following - current, 364 | 371));
            long_years += i64::from(following - current == 371);
            for (month, length) in months.into_iter().enumerate() {
                for day in 1..=length {
                    let d = Date::from_time(epoch_day * DAY)?;
                    assert_eq!((d.year, d.month, d.day), (year, month as i64 + 1, day));
                    assert_eq!((d.yday, d.weekday), (epoch_day - jan1 + 1, weekday % 7));
                    let (iso_year, first) = if epoch_day < current {
                        (year - 1, week_one(jan1 - 365 - i64::from(leap(year - 1))))
                    } else if epoch_day >= following {
                        (year + 1, following)
                    } else {
                        (year, current)
                    };
                    let week = 1 + (epoch_day - first) / 7;
                    let expected = format!("{iso_year}-W{week:02}-{weekday}");
                    let (actual, _) = d.format(b"%G-W%V-%u", true).unwrap();
                    assert_eq!(
                        actual,
                        expected.as_bytes(),
                        "{year} month {} day {day}",
                        month + 1
                    );
                    epoch_day += 1;
                    weekday = weekday % 7 + 1;
                }
            }
            assert_eq!(epoch_day, next);
        }
        assert_eq!(epoch_day, -646_479);
        assert_eq!(long_years, 71);
        Ok(())
    }

    #[test]
    fn month_rollovers_survive_large_gregorian_cycle_shifts() -> Result<()> {
        // Shift the leap century 2000 close to both tm_year limits.
        // Each 400-year shift is a whole number of weeks.
        for cycles in [-5_368_709_i64, -5, 0, 5_368_702] {
            let year = 2000 + 400 * cycles;
            let jan1 = 10_957 + 146_097 * cycles;
            for (offset, month, day) in [(0, 1, 1), (59, 2, 29), (60, 3, 1), (365, 12, 31)] {
                let midnight = (jan1 + offset) * DAY;
                let date = Date::from_time(midnight)?;
                assert_eq!((date.year, date.month, date.day), (year, month, day));
                assert_eq!(date.weekday, (6 + offset) % 7);
                assert_eq!((date.hour, date.min, date.sec), (0, 0, 0));
                let previous = Date::from_time(midnight - 1)?;
                assert_eq!((previous.hour, previous.min, previous.sec), (23, 59, 59));
                let expected = match offset {
                    0 => (year - 1, 12, 31),
                    59 => (year, 2, 28),
                    60 => (year, 2, 29),
                    _ => (year, 12, 30),
                };
                assert_eq!((previous.year, previous.month, previous.day), expected);
            }
        }
        Ok(())
    }

    #[test]
    fn gregorian_cycle_roundtrips() -> Result<()> {
        for day in -73048..=73048 {
            let d = Date::from_time(day * DAY)?;
            let before = month_lengths(d.year)[..d.month as usize - 1]
                .iter()
                .sum::<i64>();
            assert_eq!(january(d.year) + before + d.day - 1, day);
            assert!((1..=month_lengths(d.year)[d.month as usize - 1]).contains(&d.day));
        }
        Ok(())
    }
}
