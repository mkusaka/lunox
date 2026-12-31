"""Check that Verus executable kernels agree with ordinary Rust.

Methods use four spaces of indentation. Signatures may span multiple lines.
Verus counterparts may prefix proof statements, followed by the complete
executable body. Compare the latter verbatim after removing outer indentation.
No mutation test reads this file or the Verus sources.
"""
from pathlib import Path
import re
from textwrap import dedent, indent

ROOT = Path(__file__).resolve().parents[1]
KERNELS = [
    ("vm", "handler_frames", "native_call_full"),
    ("vm", "handler_frames", "enter_library_heap"),
    ("vm", "handler_frames", "leave_library_heap"),
    ("debug", "host_entries", "short_span"),
    ("source_labels", "host_entries", "label_row"),
    ("vm", "border", "sparse_border"),
    ("debug", "debug_indices", "debug_integer"),
    ("debug", "info_options", "info_extent"),
    ("debug", "frame_lookup", "frame_index"),
    ("host_debug", "frame_lookup", "frame_level"),
    ("host_debug", "frame_lookup", "exposed_local"),
    ("traceback", "frame_lookup", "trace_row"),
    ("debug", "debug_indices", "upvalue_replacement"),
    ("bytevm", "fragments/debug_join", "direct_captures"),
    ("bytevm", "joined", "live_upvalues"),
    ("coroutine", "host_status", "host_lua_status"),
    ("coroutine", "host_switch", "test_count"),
    ("coroutine", "host_switch", "has_thread"),
    ("coroutine", "host_switch", "is_yieldable"),
    ("coroutine", "host_switch", "enter"),
    ("coroutine", "host_switch", "leave"),
    ("coroutine", "host_switch", "switch"),
    ("host_lines", "line_fields", "line_fields"),
    ("locals", "debug_indices", "temporary"),
    ("locals", "debug_indices", "hidden_offset"),
    ("ops", "fragments/registration", "truth"),
    ("vm", "fragments/registration", "needs_close"),
    ("bytevm", "fragments/registration", "add"),
    ("vm", "finalization", "close_arguments"),
    ("vm", "fragments/lookup", "close_metamethod"),
    ("diagnostics", "fragments/retry", "protected_error"),
    ("vm", "fragments/protected", "at"),
    ("bytevm", "fragments/continuation", "error_argument"),
    ("debug", "fragments/retry", "overflow_site"),
    ("storage", "deferred", "array_resume"),
    ("storage", "deferred", "argument_hint"),
    ("coroutine", "fragments/protected", "normal_close_depth"),
    ("gc", "fragments/handler_roots", "slot"),
    ("gc", "fragments/bootstrap", "linked_bootstrap"),
    ("vm", "fragments/bootstrap", "stream_binding"),
    ("storage", "deferred", "fast_placement"),
    ("diagnostics", "fragments/retry", "next_handler_depth"),
    ("vm", "fragments/retry", "protected_native_error"),
    ("vm", "fragments/retry", "reject_protected_overflow"),
    ("bytevm", "fragments/live_close", "rebind_closers"),
    ("symbols", "writer", "writes_register"),
    ("symbols", "writer", "writer_step"),
    ("bytevm", "writer", "blame_register"),
    ("diagnostics", "redirect", "argument_position"),
    ("diagnostics", "redirect", "next_redirect"),
    ("vm", "fragments/ordinary", "begin_close_error"),
    ("vm", "fragments/ordinary", "record_close_success"),
    ("vm", "fragments/ordinary", "finish_close_error"),
    ("bytevm", "fragments/pending", "advance_close"),
    ("bytevm", "fragments/pending", "pending_count"),
    ("bytevm", "fragments/pending", "commit_return"),
    ("coroutine", "fragments/protected", "charged_boundary"),
    ("coroutine", "fragments/protected", "forward_protected_overflow"),
    ("coroutine", "fragments/protected", "charged_depth"),
    ("coroutine", "fragments/protected", "protected_boundary"),
    ("coroutine", "fragments/protected", "recovery_handler"),
    ("coroutine", "fragments/protected", "suspend_closer"),
    ("coroutine", "fragments/protected", "resume_closer"),
    ("codegen", "fragments/environment", "add_name"),
    ("codegen", "fragments/environment", "copy_outer"),
    ("codegen", "fragments/environment", "child_environment"),
    ("bytevm", "fragments/upvalues", "bind_slots"),
    ("codegen", "fragments/upvalues", "upvalue_slot"),
    ("codegen", "fragments/upvalues", "resolve_parent"),
    ("codegen", "fragments/upvalues", "child_upvalue"),
    ("debug", "hook_count", "set_host_hook"),
    ("debug", "hook_count", "count_event"),
    ("debug", "hook_count", "hook_top"),
    ("debug", "hook_count", "take_named"),
    ("debug", "hook_count", "transfer_status"),
    ("locals", "hook_count", "edit_local"),
    ("locals", "hook_count", "hook_gap"),
    ("locals", "hook_count", "hook_cell"),
    ("debug", "hook_count", "hook_flags"),
    ("storage", "deferred", "compact_sparse"),
    ("storage", "deferred", "field_candidate"),
    ("codegen", "fragments/sequence", "specialize_code"),
    ("codegen", "fragments/sequence", "return_rewrite_allowed"),
    ("codegen", "fragments/sequence", "captures_stack"),
    ("codegen", "fragments/sequence", "has_closer"),
    ("codegen", "fragments/sequence", "specialize_return"),
    ("opcode", "fragments/abc", "abc_bits"),
    ("bytevm", "fragments/arguments", "hole_prefix"),
    ("bytevm", "fragments/arguments", "snapshot_holes"),
    ("bytevm", "fragments/arguments", "argument_gap"),
    ("vm", "fragments/continuation", "at"),
    ("bytevm", "fragments/continuation", "pause_hook"),
    ("bytevm", "fragments/continuation", "take_destination"),
    ("bytevm", "fragments/continuation", "accept"),
    ("bytevm", "fragments/continuation", "complete"),
    ("bytevm", "fragments/continuation", "evaluate"),
    ("lowering", "fragments/loop_words", "bx_word"),
    ("lowering", "fragments/loop_words", "loop_words"),
    ("validate", "fragments/loop_words", "loop_matches"),
    ("host_api", "host_load", "load_boundaries"),
    ("host_api", "host_load", "load_length"),
    ("host_api", "host_load", "load_splits"),
    ("lowering", "fragments/branch", "comparison_order"),
    ("lowering", "fragments/branch", "compare_small"),
    ("lowering", "fragments/branch", "compare_pool"),
    ("compiler", "captures", "capture_start"),
    ("compiler", "captures", "capture_route"),
    ("gc", "queue", "pop_mark"),
    ("host_api", "queue", "identity"),
    ("gc", "queue", "defer_value"),
    ("gc", "guest_layout", "cell_cost"),
    ("lowering", "fragments/branch", "jump_word"),
    ("lowering", "fragments/branch", "relation"),
    ("lowering", "fragments/branch", "boolean_words"),
    ("lowering", "fragments/lowering", "indexed_event"),
    ("lowering", "fragments/lowering", "indexed_pair"),
    ("host_api", "host_stack", "worker_room"),
    ("vm", "host_stack", "library_worker_limit"),
    ("host_api", "host_stack", "thread_baseline"),
    ("host_api", "host_stack", "replace_stack"),
    ("host_api", "host_stack", "replace_thread"),
    ("host_api", "host_stack", "stack_target"),
    ("host_api", "host_stack", "call_prefix"),
    ("host_api", "host_stack", "transfer_prefix"),
    ("host_api", "host_stack", "thread_prefix"),
    ("host_api", "host_stack", "caller_slots"),
    ("host_api", "host_stack", "callback_target"),
    ("coroutine", "host_stack", "resumed_prefix"),
    ("host_api", "host_stack", "frame_target"),
    ("host_api", "host_stack", "reserve_stack"),
    ("host_files", "host_input", "read_binding"),
    ("host_files", "host_input", "write_binding"),
    ("host_files", "host_input", "print_binding"),
    ("host_files", "host_input", "block_fits"),
    ("host_files", "host_input", "promotion_request"),
    ("reader", "host_input", "number_step"),
    ("reader", "host_input", "number_span"),
    ("reader", "host_input", "file_mode"),
    ("reader", "host_input", "callback_values"),
    ("reader", "host_input", "write_end"),
    ("reader", "host_input", "line_tail"),
    ("reader", "host_input", "standard_operation"),
    ("reader", "host_input", "stream_pair"),
    ("reader", "host_input", "host_buffer_size"),
    ("reader", "host_input", "write_progress"),
    ("host_input", "host_input", "input_count"),
    ("host_input", "host_input", "pushback"),
    ("host_api", "host_input", "stdin_reply_fits"),
    ("host_api", "host_input", "stream_errno"),
    ("host_api", "host_threads", "continuation_boundary"),
    ("coroutine", "host_threads", "resume_count"),
    ("chunk", "fragments/constants", "string_budget"),
    ("chunk", "fragments/constants", "string_field"),
    ("host_api", "host_entries", "object_reply"),
    ("host_api", "host_entries", "resize_token"),
    ("host_api", "host_entries", "native_handle"),
    ("host_libraries", "host_entries", "search_thread"),
    ("debug", "host_upvalues", "next_upvalue"),
    ("codegen", "fragments/constants", "constant_words"),
    ("codegen", "fragments/constants", "short_constant"),
    ("codegen", "fragments/constants", "can_emit_self"),
    ("codegen", "fragments/constants", "frame_size"),
    ("codegen", "fragments/lowering", "immediate_pair"),
    ("lowering", "fragments/lowering", "immediate"),
    ("lowering", "fragments/lowering", "emit_immediate"),
    ("chunk", "varint", "extend_group"),
    ("chunk", "varint", "read_groups"),
    ("io", "varint", "decimal_step"),
    ("integer_body", "host_resume", "batch_products"),
    ("integer_body", "host_resume", "resume_index"),
    ("lowering", "fragments/lowering", "ending_binding"),
    ("lowering", "fragments/lowering", "local_slot"),
    ("codegen", "fragments/lowering", "capture_position"),
    ("lowering", "fragments/lowering", "emit_register"),
    ("storage", "migration", "migration_slot"),
    ("table_growth", "migration", "sparse_remainder"),
    ("table_growth", "migration", "select_prefix"),
    ("storage", "bitmap", "guest_storage"),
    ("host_copies", "copies", "shared_identity"),
    ("host_copies", "copies", "next_copy"),
    ("host_copies", "copies", "owner_alive"),
    ("host_copies", "copies", "retain_copy"),
    ("bytevm", "fragments/constructor", "list_key"),
    ("bytevm", "concat", "concat_window"),
    ("bytevm", "fragments/metamethod_site", "concat_pair"),
    ("bytevm", "fragments/metamethod_site", "metamethod_site"),
    ("bytevm", "concat", "fetch_word"),
    ("gc", "concat", "charge"),
    ("validate", "concat", "register_span"),
    ("vm", "selection", "select_offset"),
    ("locals", "selection", "extra_index"),
    ("locals", "selection", "extra_count_key"),
    ("vm", "selection", "vararg_space"),
    ("vm", "selection", "vararg_width"),
    ("vm", "selection", "vararg_count"),
    ("vm", "selection", "selector_prefix"),
    ("vm", "assignment", "assignment_conflict"),
    ("vm", "assignment", "push_pending"),
    ("compiler", "assignment", "integer_key"),
    ("compiler", "assignment", "key_falls_through"),
    ("vm", "assignment", "save_environment"),
    ("vm", "assignment", "global_start"),
    ("codegen", "assignment", "short_constant"),
    ("vm", "assignment", "vararg_width"),
    ("codegen", "assignment", "adjusted_arity"),
    ("codegen", "assignment", "rewrite_conflict"),
    ("codegen", "assignment", "frame_size"),
    ("table_growth", "identity", "slot_key"),
    ("table_growth", "identity", "array_offset"),
    ("storage", "identity", "dense_run"),
    ("numeric_loop", "register", "integer_remaining"),
    ("numeric_loop", "register", "integer_next"),
    ("bytevm", "register", "result_end"),
    ("bytevm", "register", "split_range"),
    ("bytevm", "open_results", "adopt_prefix"),
    ("bytevm", "open_results", "return_len"),
    ("bytevm", "open_results", "split_holes"),
    ("bytevm", "open_results", "truncate"),
    ("validate", "register", "branch_target"),
    ("compiler", "prototype", "registers_fit"),
    ("compiler", "prototype", "live_registers"),
    ("compiler", "prototype", "constructor_room"),
    ("compiler", "prototype", "constructor_batch"),
    ("compiler", "prototype", "list_field"),
    ("compiler", "prototype", "binding_space"),
    ("compiler", "prototype", "register_overflow"),
    ("compiler", "prototype", "parser_advance"),
    ("validate", "prototype", "vararg_adjustment"),
    ("validate", "prototype", "vararg_register"),
    ("validate", "prototype", "valid_descriptor"),
    ("validate", "prototype", "valid_captures"),
    ("validate", "flow", "instruction_width"),
    ("validate", "flow", "needs_successor"),
    ("validate", "flow", "verify_edges"),
    ("validate", "flow", "top_flow"),
    ("validate", "flow", "advance_top"),
    ("validate", "flow", "check_entry"),
    ("bytevm", "flow", "open_top"),
    ("bytevm", "flow", "result_end"),
    ("validate", "flow", "branch_target"),
    ("validate", "flow", "target"),
    ("validate", "flow", "loop_matches"),
    ("bytevm", "flow", "fetch_word"),
    ("bytevm", "flow", "fetch_extra"),
    ("bytevm", "flow", "fetch_arithmetic"),
    ("bytevm", "flow", "jump_pc"),
    ("bytevm", "flow", "paired_jump"),
    ("bytevm", "flow", "native_tail_return"),
    ("validate", "frame", "register_span"),
    ("gc", "frame", "parked_suffix"),
    ("gc", "frame", "slot_prefix"),
    ("gc", "frame", "root_slots"),
    ("storage", "bitmap", "traversal_charge"),
    ("gc", "bitmap", "start_host_cycle"),
    ("gc", "bitmap", "prototype_charge"),
    ("gc", "bitmap", "host_thread_charge"),
    ("gc", "bitmap", "advance_work"),
    ("gc", "bitmap", "step_credit"),
    ("gc", "fragments/host_budget", "list_sweeps"),
    ("gc", "bitmap", "all_sweeps"),
    ("gc", "fragments/host_budget", "sweep_batches"),
    ("gc", "fragments/host_budget", "callback_starts"),
    ("gc", "fragments/host_budget", "sweep_pause"),
    ("coroutine", "bitmap", "forget_wrapper"),
    ("gc", "generations", "finish_mark"),
    ("gc", "string_batch", "charge_count"),
    ("gc", "string_batch", "percent_ceiling"),
    ("gc", "string_batch", "step_quota"),
    ("gc", "string_batch", "threshold"),
    ("gc", "string_batch", "due"),
    ("gc", "string_batch", "charges_until_due"),
    ("gc", "frame", "mark"),
    ("gc", "frame", "frame"),
    ("gc", "frame", "restore"),
    ("bytevm", "register", "primitive_integer"),
    ("bytevm", "fragments/fallback", "arithmetic_operands"),
    ("ops", "register", "shift"),
    ("stdlib", "string_batch", "repeat_overflow"),
    ("string_call", "string_batch", "transform_batch"),
    ("string_call", "string_batch", "transform_needed"),
    ("table", "unpack", "unpack_offset"),
    ("table", "table_move", "move_count"),
    ("table", "table_move", "sequence_position"),
    ("table", "table_move", "gap_edges"),
    ("gc", "fragments/table_roots", "value"),
    ("table", "fragments/table_roots", "sequence_read"),
    ("table", "fragments/table_roots", "sequence_write"),
    ("table", "fragments/table_roots", "copy_index"),
    ("table", "table_sort", "sort_pivot"),
    ("table", "table_sort", "sort_halves"),
    ("table", "fragments/table_scans", "sort_get"),
    ("table", "fragments/table_scans", "sort_swap"),
    ("table", "fragments/table_scans", "partition"),
    ("table", "fragments/table_scans", "sort_range"),
    ("ops", "floor", "floor_pair"),
    ("gc", "guest_layout", "closure_bytes"),
    ("gc", "guest_layout", "prototype_bytes"),
    ("gc", "guest_layout", "string_bytes"),
    ("host_lifetime", "guest_layout", "external_bytes"),
    ("gc", "bitmap", "userdata_bytes"),
    ("gc", "finalization", "pend_finalizer"),
    ("gc", "finalization", "combine_finalizers"),
    ("reader", "finalization", "standard_stream"),
    ("reader", "finalization", "plain_stream"),
    ("gc", "finalization", "begin_finalization"),
    ("bytevm", "finalization", "pop_from"),
    ("gc_edges", "bitmap", "weak_mode"),
    ("gc_edges", "bitmap", "entry_edges"),
    ("gc_edges", "bitmap", "endpoint_live"),
    ("gc_edges", "bitmap", "slot"),
    ("gc_edges", "bitmap", "object"),
    ("register_loop", "batch", "batch"),
    ("lexer", "lexer", "identifier_len"),
    ("lexer", "lexer", "literal_run"),
    ("stdlib", "loaded_name", "option_length"),
    ("stdlib", "radix", "radix_step"),
    ("stdlib", "radix", "radix_integer"),
    ("stdlib", "loops", "number_space"),
    ("stdlib", "loops", "ldexp_step"),
    ("stdlib", "loops", "numeric_span"),
    ("lexer", "loops", "signed_digit"),
    ("lexer", "hexadecimal", "exponent_digits"),
    ("lexer", "loops", "decimal_integer"),
    ("numeric_loop", "loops", "integer_remaining"),
    ("numeric_loop", "loops", "integer_next"),
    ("pattern", "pattern_capture", "retry_level"),
    ("pattern", "pattern_capture", "backreference"),
    ("pattern", "pattern_capture", "capture_at"),
    ("pattern", "pattern_capture", "capture_count"),
    ("pattern", "pattern_capture", "pattern_position"),
    ("pattern", "pattern_capture", "capture_remaining"),
    ("gmatch", "pattern_capture", "unchanged_subject_slot"),
]


def check(module, model, name):
    rust = (ROOT / "src" / f"{module}.rs").read_text(encoding="utf8")
    verus = (ROOT / "verification" / f"{model}.rs").read_text(encoding="utf8")
    if name == "unchanged_subject_slot":
        projection = """        if let Some(index) = unchanged_subject_slot(discarded) {
            // Lua returns its current first slot when no match changed.
            values[0].clone_from(&slots[index]);
        }
        Ok(values)
"""
        if rust.count(projection) != 1:
            raise ValueError("review current subject slot selection after unchanged substitution")
    if name == "retry_level":
        blocks = (
            """        let mut stack: Vec<Choice> = Vec::new();
        // Lua counts active calls to match(), including the initial
        // call and capture boundaries. Tail transitions cost no depth.
        let mut depth = 1;
        'scan: loop {
            debug_assert!(stack.len() < depth);
            if depth > MAX_MATCH_DEPTH {
                return Err("pattern too complex".into());
            }
""",
            """                    match p.get(end) {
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
""",
            """            while let Some(frame) = stack.last_mut() {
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
""",
        )
        if (any(rust.count(block) != 1 for block in blocks)
                or rust.count("stack.push(Choice {") != 2
                or rust.count("const MAX_MATCH_DEPTH: usize = 200;") != 1):
            raise ValueError("review quantifier depth and choice restoration")
    if name == "backreference":
        dispatch = """                    match backreference(&captures, number) {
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
                    }"""
        if rust.count(dispatch) != 1:
            raise ValueError("review position capture retry and span comparison")
    if name == "capture_at":
        projection = """    fn capture(&self, index: usize) -> Result<Capture> {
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

"""
        if rust.count(projection) != 1:
            raise ValueError("review pattern capture publication order and prefix errors")
        start = rust.index("#[derive(Clone, Copy)]\nenum Capture {")
        end = rust.index("enum Retry {", start)
        if dedent(verus[verus.index("    #[derive(Clone, Copy)]"):verus.index("    spec fn selected(")]) != rust[start:end]:
            raise ValueError("review pattern capture representation")
    if name == "resume_index":
        identity = """fn identity_batch(index: i64, remaining: u64) -> Option<(usize, i64, u64)> {
    let n = remaining.checked_sub(1)? % 1024 + 1;
    Some((n as usize, index.wrapping_add(n as i64), remaining - n))
}"""
        fixed = """fn batch_bounds(remaining: u64) -> (u64, Option<u64>) {
    const BATCH: u64 = 1024;
    (remaining.min(BATCH - 1) + 1, remaining.checked_sub(BATCH))
}"""
        if rust.count(identity) != 1 or rust.count(fixed) != 1:
            raise ValueError("review the fixed batch and residual polling schedules in loop_visits.smt2")
        poll = """fn poll(vm: &mut Lua, _control: &mut Control, _left: u64) -> super::Result<bool> {
    vm.tick()?;
    #[cfg(feature = "c-host")]
    if vm.debug_state.hook_enabled {
        let (Value::Int(x), Value::Int(step), Value::Int(count)) =
            (&mut _control.index, &_control.step, &mut _control.counter)
        else {
            unreachable!("integer loop checked before first store")
        };
        *x = resume_index(*x, *step, *count as u64, _left);
        *count = _left as i64;
        return Ok(true);
    }
    Ok(false)
}"""
        if rust.count(poll) != 1 or rust.count("poll(vm, control, remaining)?") != 5:
            raise ValueError("review residual counts and hook reconstruction across integer batches")
    if name == "batch_products":
        branch = """    if matches!(op, Op::Mul) {
        assert!(op.commutative());
        assert!(batch_products(acc, operand, value, op.eval(operand, acc)));
    } else if op.commutative() {
        assert_eq!(value, op.eval(operand, acc));
    }"""
        if rust.count(branch) != 1:
            raise ValueError("review both multiplication orders in the one-step Kani proof")
    if name in ("identifier_len", "literal_run"):
        # Strip only the exact loop annotations. All executed bytes, including
        # both early returns, must still match the implementation.
        invariant = """            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> name_byte(#[trigger] bytes@[i],i),
                forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]<128,
            decreases bytes.len()-n,
        {""" if name == "identifier_len" else """            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> !control(#[trigger] bytes@[i],delimiter,escape),
            decreases bytes.len()-n,
        {"""
        verus = verus.replace("while n < bytes.len()\n" + invariant, "while n < bytes.len() {")
        scan = """        let n = identifier_len(self.rest());
        if n != 0 {
            self.advance(n);
            if I::STREAMING {
                while self
                    .peek()
                    .is_some_and(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    self.advance(1);
                }
            }
            let word = str::from_utf8(self.spelling()).map_err(|_| "invalid identifier")?;"""
        if rust.count(scan) != 1:
            raise ValueError("review the identifier prefix and suffix")
    if name == "unpack_offset":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        tick = """    fn tick(&mut self) -> Result<()> {
        self.check_exit()?;
        #[cfg(feature = "c-host")]
        if self.peer.is_some() && !self.host_poll_hooks()? {
            return Err("not enough memory".into());
        }
        if self.command_diagnostics && crate::interrupt_pending() {
            return Err("interrupted!".into());
        }
        if let Some(n) = &mut self.budget {
            *n = n.checked_sub(1).ok_or("execution budget exceeded")?;
        }
        Ok(())
    }"""
        fill = """fn unpack_holes(
    values: &mut Values,
    count: usize,
    mut interrupted: impl FnMut() -> bool,
) -> Result<()> {
    for _ in 0..count {
        if interrupted() {
            return Err("interrupted!".into());
        }
        values.push(Value::Nil);
    }
    Ok(())
}"""
        buffer = """    fn unpack_buffer(&mut self, count: usize) -> Result<Values> {
        debug_assert!(count > 0 && self.budget.is_none());
        let mut values = Vec::new();
        values
            .try_reserve_exact(count)
            .map_err(|_| "not enough memory")?;
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            // A peer can observe each tick and can itself request exit.
            for _ in 0..count {
                self.tick()?;
                values.push(Value::Nil);
            }
            return Ok(values);
        }
        // With no peer, budget or guest callback only an interrupt can
        // change the outcome of a tick while this buffer is being filled.
        self.check_exit()?;
        if self.command_diagnostics {
            unpack_holes(&mut values, count, crate::interrupt_pending)?;
        } else {
            values.resize_with(count, || Value::Nil);
        }
        Ok(values)
    }"""
        branch = """            if let Value::Table(id) = row.get(self, 0)
                && self.budget.is_none()
                && let Some(tables) = self.sparse_unpack_chain(id, count, &mut chain)
            {
                let mut values = self.unpack_buffer(count)?;"""
        if vm.count(tick) != 1 or any(rust.count(part) != 1 for part in (fill, buffer, branch)):
            raise ValueError("review sparse unpack interrupt and exit checks")
    if name == "stream_binding":
        gc = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        streams = """const STREAMS: [(usize, usize); 2] = [
    (Builtin::Stdout.id(), Builtin::FileMeta.id()),
    (Builtin::Stderr.id(), Builtin::FileMeta.id()),
];"""
        read = """        match std::cell::LazyCell::get(&self.metatables) {
            Some(map) => map.get(&id).copied(),
            None => stream_binding(id, STREAMS),
        }"""
        attach = """        if std::cell::LazyCell::get(&self.metatables).is_some()
            || super::stream_binding(id, super::STREAMS) != Some(mt)
        {
            self.metatables.insert(id, mt);
        }"""
        init = "metatables: std::cell::LazyCell::new(|| HashMap::from(STREAMS)),"
        registration = """        const OUT: usize = super::STREAMS[0].0;
        const ERR: usize = super::STREAMS[1].0;
        const LOW: u64 = (1u64 << OUT) | (1u64 << ERR);
        const { assert!(OUT != ERR) };
        Self {
            order: Cow::Borrowed(&[OUT, ERR]),
            low: LOW,
            ..Self::default()
        }"""
        shutdown = """        if self.quiet_stream_shutdown(&self.finalizers.order) {
            return (self.take_output(), None);
        }
        self.shutdown()"""
        dispatch = """        self.exit_request = None;
        let pending = std::mem::take(&mut self.finalizers.order);
        self.finalize(pending.into_owned());
        // Closing drains the queue even after an emergency collection.
        while std::mem::take(&mut self.finalizers.interrupted) {
            self.finalize(Vec::new());
        }
        (self.take_output(), self.take_exit_request())"""
        if (gc.count(registration) != 1
                or gc.count("self.finalizers.order.to_mut().push(id);") != 1
                or gc.count(shutdown) != 1
                or gc.count(dispatch) != 1
                or rust.count("finalizers: gc::Finalizers::standard_streams(),") != 1):
            raise ValueError("review initial stream finalizer order and membership")
        if (rust.count(streams) != 1 or rust.count(init) != 1 or rust.count(read) != 1
                or gc.count(attach) != 1):
            raise ValueError("review initial metatable projection and first mutation")
    if name == "linked_bootstrap":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        layout, = re.findall(r"^enum Builtin \{(.*?)^\}", vm, re.M | re.S)
        model_slots, = re.findall(r"enum Builtin \{([^}]+)\}", verus)
        if ("=" in layout or not layout.strip().startswith("Global,")
                or re.findall(r"\w+", layout) != re.findall(r"\w+", model_slots)
                or "lua.install_boot_slots(command);" not in vm
                or "factories[0] = globals.factory();" not in vm
                or "primitive_metatables[meta::STRING_PRIMITIVE] = Some(Builtin::StringMeta.id());" not in vm
                or "readers.file_metatable = Some(Builtin::FileMeta.id());" not in vm
                or "readers.stderr_id = Some(Builtin::Stderr.id());" not in vm
                or "registry: Builtin::Registry.id()," not in vm
                or "stdout_id: Builtin::Stdout.id()," not in vm
                or "let mut factories: TableFactories = [Table::new; Builtin::Os.id() + 1];" not in vm
                or "self.tables.push(TableSlot::new(factory));" not in vm
                or re.findall(r"^ +install!\((\w+)", vm, re.M) != re.findall(r"\w+", model_slots)
                or "if command {\n            install!(Os);\n        }" not in vm
                or "Self::open_package(&mut factories, command);" not in vm
                or "Self::install_command_defaults(&mut factories);" not in vm
                or "install!(Global, Self::COMMAND_FACTORIES[0]);" not in vm
                or "install!(Loaded, Self::COMMAND_FACTORIES[1]);" not in vm):
            raise ValueError("review reserved arena layout and command-only OS slot")
        storage = (ROOT / "src/storage.rs").read_text(encoding="utf8")
        fields, = re.findall(r"^const GLOBAL_FIELDS: .*?^\];", storage, re.S | re.M)
        excerpt = "".join(f"// {line}\n" for line in fields.splitlines())
        if verus.count("// BEGIN GLOBAL FIELDS\n" + excerpt + "// END GLOBAL FIELDS") != 1:
            raise ValueError("review deferred global field identities and outgoing edges")
        meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
        arithmetic, = re.findall(r"const STRING_ARITHMETIC: .*?= \[(.*?)\];", meta, re.S)
        events = re.findall(r'\("([^"]+)",', arithmetic)
        if len(set(events)) != 8 or set(events) & {"__index", "__tostring", "__close"}:
            raise ValueError("review disjoint string metatable events")
        # Require review when a linked initializer gains or loses an edge.
        for module_name, method in (("meta", "init_string_metatable"), ("io", "open_io"),
                                    ("package", "open_package"), ("debug", "open_registry"),
                                    ("reader", "create_file_metatable"),
                                    ("meta", "set_raw_metatable"), ("meta", "metamethod")):
            source = (ROOT / f"src/{module_name}.rs").read_text(encoding="utf8")
            body, = re.findall(rf"^    pub\(super\) (?:const )?fn {method}\(.*?^    \}}", source, re.M | re.S)
            projection = [line.strip() for line in body.splitlines()
                          if "Builtin::" in line or "Value::" in line or "TableSlot::" in line
                          or "factories[" in line or "|| loaded(" in line]
            if method in ("set_raw_metatable", "metamethod"):
                projection = [line.strip() for line in body.splitlines()]
            start = f"// BEGIN {method}\n"
            end = f"// END {method}"
            if verus.count(start + "".join(f"// {line}\n" for line in projection) + end) != 1:
                raise ValueError(f"review deferred references in {method}")
        reader = (ROOT / "src/reader.rs").read_text(encoding="utf8")
        unopened = """    pub(super) fn unopened_file_metatable(&self, mt: usize) -> bool {
        mt == super::Builtin::FileMeta.id()
            && self.readers.file_metatable == Some(mt)
            && super::TableSlot::get(&self.tables[mt]).is_none()
    }"""
        if (reader.count(unopened) != 1 or reader.count("if !self.unopened_file_metatable(mt)") != 1
                or rust.count("if (self.unopened_file_metatable(mt)") != 1):
            raise ValueError("review lazy file handler registration and shutdown")
    if name == "repeat_overflow":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        marker = """                    if let Some(_buffered) =
                        crate::stdlib::repeat_overflow(text.len(), separator, count)
                    {
                        let message = "resulting string too large";
                        #[cfg(all(feature = "c-host", target_os = "linux"))]
                        if self.peer.is_some() {
                            if _buffered {
                                args.push(self.host_buffer_marker()?);
                            }
                            return self.host_located_error(args, message.as_bytes().to_vec());
                        }
                        return Err(self.caller_location(message.into()));
                    }"""
        if vm.count(marker) != 1:
            raise ValueError("review repeat overflow and auxiliary error marker")
    if name == "block_fits":
        constant = "const FILE_BLOCK: usize = 1024;"
        if rust.count(constant) != 1 or verus.count(constant) != 1:
            raise ValueError("file block size diverged from the proof")
    if name == "resume_count":
        result = """        let (status, values) = match outcome {
            Ok(out) => (self.host_status(id), out),
            Err(err) => {
                let status = self.host_status(id);
                slots.clear();
                let mut frame = self.threads.test_slots.remove(&id).unwrap_or_default();
                frame.push(err);
                if let Some(State::Failed(_, saved, kind @ Failure::Runtime)) =
                    self.threads.states.get_mut(&id)
                {
                    *saved = Value::Nil;
                    *kind = Failure::Exposed;
                }
                (status, frame)
            }
        };
        let yielded = values.len();
        if status == 1 {
            self.threads.peer_prefix.entry(id).or_default();
            self.threads.expose_peer_slots(id, slots);
        } else if status == 0
            && let Some(prefix) = self.threads.peer_prefix.remove(&id)
        {
            *slots = prefix;
        }
        slots.extend(values);
        let n = resume_count(true, status == 1, slots.len(), yielded).ok_or("stack overflow")?;
        Ok((status, n.to_le_bytes().to_vec()))"""
        if rust.count(result) != 1:
            raise ValueError("review final error result, visible stack and count")
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        wire = """            let mut error_status = 0;
            if let Err(e) = &result {
                let error = self.pending_error.take().unwrap_or_else(|| {
                    // A self-close unwinds past this request. Its private
                    // signal must never allocate a guest diagnostic.
                    if self.threads.closing_self() {
                        bytes(e)
                    } else {
                        self.generated_diagnostic(e)
                    }
                });
                if self.host_allocation_error(&error) {
                    error_status = 4;
                }
                stack.values.push(error);
            }"""
        send_error = "Err(e) => send(Reply::Error, error_status, e.as_bytes())?,"
        client = (ROOT / "c-host/client.c").read_text(encoding="utf8")
        diagnostic = """        if (status==LX_ERROR) {
            while (format_depth) {
                ReadBox *box=active_format(L,format_ids,format_depth,format_ids[format_depth-1]);
                --format_depth;
                drop_read(L,box);
            }
            /* The VM already put the error object on the Lua stack.
             * Drain the diagnostic without allocating. Roll back handles
             * the VM did not accept before unwinding to the caller. */
            drain_payload(L,(size_t)n,0);
            if (!strcmp(op,"external")) dispose_handle(L,-a);
            if (!strcmp(op,"ud") || !strcmp(op,"tablecommit")) {
                int64_t id;
                if (len!=sizeof(id)) abort();
                memcpy(&id,data,sizeof(id));
                if (op[0]=='u') dispose_handle(L,id);
                else release_identity(L,identity_slot(L,id));
            }
            /* A temporary memory error belongs to the request. A direct
             * lua_error can throw the same interned string as a real slot. */
            if (value==LUA_ERRMEM && L->handler) longjmp(*L->handler,4);
            return lua_error(L);
        }"""
        jump = """        case 1: cancel_continuations(L,checkpoint); break;
        case 4: cancel_continuations(L,checkpoint); result=-5; break;"""
        direct = """int lua_error(lua_State *L) {
    if(L->handler) longjmp(*L->handler,1);"""
        default = "volatile int result = -1;"
        if (host.count(wire) != 1 or host.count(send_error) != 1 or host.index(wire) >= host.index(send_error)
                or client.count(diagnostic) != 1 or client.count(jump) != 1
                or client.count(direct) != 1 or client.count(default) != 1
                or client.index(default) >= client.index(jump)):
            raise ValueError("review temporary memory error transport and jump result")
        owned = """    if (frame && (result>=0 || result==-1 || result==-5)) {
        int64_t has_record=1;
        memcpy(header+24,&has_record,8);
    }"""
        confirm = """        if (status == LX_RETAIN_FRAME || status == LX_RELEASE_FRAME) {
            lua_State *t=try_thread_state(L,value);
            if (!t) abort();
            int ok=status==LX_RETAIN_FRAME ? retain_record(t->frames) : release_record(t->frames);
            if (!ok) abort();
            continue;
        }"""
        reset_frames = """    #[cfg(target_os = "linux")]
    pub(super) fn host_reset_frames(&self) -> Result<()> {
        let id = self.threads.current;
        if let Some(peer) = &self.peer
            && peer.thread_handles.contains(&id)
        {
            let tid = i64::try_from(id).map_err(|_| "invalid reset thread")?;
            send(Reply::ResetFrames, tid, &[])?;
        }
        Ok(())
    }"""
        release_frames = """        if (status == LX_RESET_FRAMES) {
            lua_State *t=try_thread_state(L,value);
            if (!t) abort();
            cancel_continuations(t,0);
            reset_records(t->frames);
            continue;
        }"""
        cancel_owner = """    pub(super) fn host_cancel_frame(&self, handle: i64) -> Result<()> {
        let tid = i64::try_from(self.threads.current).map_err(|_| "invalid callback thread")?;
        send(Reply::CancelFrame, handle, &tid.to_le_bytes())
    }"""
        cancel_dispatch = """        if (status == LX_CANCEL_FRAME) {
            int64_t tid;
            if (!transfer(L->fd,&tid,sizeof(tid),0) || tid<0) abort();
            lua_State *t=try_thread_state(L,tid);
            if (!t) abort();
            (void)take_k(t,value,unpark_frame(t->frames,value));
            continue;
        }"""
        if host.count(cancel_owner) != 1 or client.count(cancel_dispatch) != 1:
            raise ValueError("review abandoned C continuation release")
        if host.count(reset_frames) != 1 or client.count(release_frames) != 1:
            raise ValueError("review call record reset before implicit cleanup")
        if (client.count(owned) != 1 or client.count(confirm) != 1
                or host.count("self.host_finish(s, a, closing, b == 1)") != 1
                or host.count("self.host_finish(s, -1, closing, false)") != 1):
            raise ValueError("review deferred native record ownership")
        bare = """                let continuation = if a == -6 {
                    send(Reply::RetainFrame, self.threads.current as i64, &[])?;
                    super::test_api::ApiContinuation::bare_yield(slots, closing)
                } else {
                    super::test_api::ApiContinuation::peer(slots, closing, handle)
                };"""
        api = (ROOT / "src/test_api.rs").read_text(encoding="utf8")
        resume = """        if let Some((Some(_), next)) = &mut lua.threads.api_request
            && next.returning.is_some()
        {
            next.resume_with = Self::return_held;
            next.held = true;
            // A C return parks the whole frame until the last closer.
            // Keep only the result count outside the shared cells.
            if let Some(index) = lua.debug_state.locals.len().checked_sub(1)
                && lua
                    .debug_state
                    .stack
                    .get(index)
                    .is_some_and(|f| matches!(f, Function(id) if lua.callbacks.contains_key(id)))
            {
                let name: Rc<str> = Rc::from("(C temporary)");
                let cells: super::locals::Bindings = Rc::new(
                    next.slots
                        .values
                        .iter_mut()
                        .map(|value| {
                            let value = std::mem::replace(value, Nil);
                            (name.clone(), Rc::new(RefCell::new(value)))
                        })
                        .collect(),
                );
                let frame = &mut lua.debug_state.locals[index];
                let previous = std::mem::replace(&mut frame.bindings, cells.clone());
                next.prefix = Some(ParkedPeerPrefix {
                    index,
                    cells,
                    previous,
                });
                if let Some(results) = &mut next.returning {
                    results.fill(Nil);
                }
                for (_, value) in &mut next.close {
                    *value = Nil;
                }
            }
        } else {
            lua.host_release_frame()?;
        }"""
        swap_prefix = """#[cfg(feature = "c-host")]
impl FailedCallback {
    fn replace_prefix(&mut self, next: (usize, usize)) -> (usize, usize) {
        let saved = (self.unprotected, self.resume_prefix);
        self.unprotected = next.0;
        self.resume_prefix = next.1;
        saved
    }
}"""
        direct_capture = """                        let capture = matches!(target, Value::Native(_) | Value::Function(_))
                            && self.threads.peer_failure.is_some()
                            && self.debug_state.require_base.is_none()
                            && protected_boundary(stack).is_none();"""
        direct_prefix = """                        // An unprotected native entry has not pushed its
                        // own function yet. A continuation below already has.
                        #[cfg(feature = "c-host")]
                        let saved_prefix = if capture
                            && let Value::Function(id) = &target
                            && matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h > 0)
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            let prefix = self.debug_state.stack.len();
                            Some(failure.replace_prefix((prefix, prefix)))
                        } else {
                            None
                        };
                        let result = if !tail
                            && redirects == 0
                            && name.is_none()
                            && matches!(
                                target,
                                Value::Native(
                                    "coroutine.resume"
                                        | "string.gsub"
                                        | "string.format"
                                        | "print"
                                        | "tostring"
                                        | "ipairsaux"
                                ) | Value::Function(_)
                            )
                            && let Some(Activation::Lua(caller)) = stack.last()
                            && caller.release_arguments(self, &target, &args)
                        {
                            let outcome = self.invoke_transferred(target.clone(), args);
                            if let Ok(values) = &outcome {
                                self.roots.values(values);
                            }
                            outcome
                        } else {
                            let label = name
                                .take()
                                .map(|(n, k): (&str, &'static str)| (n.as_bytes(), k));
                            let outcome = self.invoke_scoped(target.clone(), args, label, false);
                            if let Ok(values) = &outcome {
                                self.roots.values(values);
                            }
                            outcome
                        };
                        #[cfg(feature = "c-host")]
                        if let Some(saved) = saved_prefix
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            failure.replace_prefix(saved);
                        }"""
        if (rust.count(swap_prefix) != 1 or rust.count(direct_capture) != 1
                or rust.count(direct_prefix) != 1 or rust.index(direct_capture) >= rust.index(direct_prefix)):
            raise ValueError("review unprotected C entry depth before pushing the function")
        capture_prefix = """                        #[cfg(feature = "c-host")]
                        let saved_prefix = if let Some(failure) = &mut self.threads.peer_failure
                            && protected_boundary(stack).is_none()
                        {
                            let prefix = self.debug_state.stack.len().saturating_sub(1);
                            Some(failure.replace_prefix((prefix, prefix)))
                        } else {
                            None
                        };
                        let out = self.guarded(|vm| {
                            continuation.prepare_resume(&mut vm.roots, &values);
                            continuation.resume(vm, values)
                        });
                        #[cfg(feature = "c-host")]
                        if let Some(saved) = saved_prefix
                            && let Some(failure) = &mut self.threads.peer_failure
                        {
                            failure.replace_prefix(saved);
                        }
                        let mut out = out?;"""
        hold_return = """        let returning = has_record && results >= 0;
        if returning {
            send(Reply::RetainFrame, self.threads.current as i64, &[])?;
        }"""
        finish_return = """        let result = if results >= 0
            && (self.threads.yield_depth != Some(self.depth) || self.debug_state.busy)
        {
            // A synchronous return copies its result suffix after __close.
            let start = s.values.len() - results as usize;
            self.host_close_slots(s, closing)
                .map(|()| s.values.split_off(start))
        } else {
            let values = closing
                .into_iter()
                .map(|slot| (slot as i64, s.get(slot as i64)))
                .collect();
            self.finish_api(s, values, outcome)
        };
        self.roots.restore(mark);
        if returning {
            super::test_api::ApiContinuation::finish_held(self)?;
        }"""
        abandon = """        #[cfg(feature = "c-host")]
        if !self.direct
            && !self.protected
            && let Some(handle) = self.peer
        {
            lua.host_cancel_frame(handle)?;
        }"""
        if api.count(abandon) != 1 or api.index(abandon) >= api.index("let held = self.held;"):
            raise ValueError("review cancellation before unwinding an interrupted call")
        if (client.count("int64_t value = result==-2 && frame ? -6 : result;") != 1
                or rust.count(capture_prefix) != 1 or host.count(hold_return) != 1
                or host.count(finish_return) != 1 or host.index(hold_return) >= host.index(finish_return)
                or api.count("Self::finish_held(lua)?;") != 1
                or host.count(bare) != 1 or api.count(resume) != 1
                or rust.count(".unwind(self, Err(message))") != 1
                or api.count("lua.host_release_frame()?;") != 2
                or host.count("send(Reply::ReleaseFrame, self.threads.current as i64, &[])") != 1):
            raise ValueError("review resumed callback errors and implicit close ownership")
        resume_error = """                if (frame) frame->handler=L->handler;
                recover_frames(L,resuming);
                result=k.resume(L,resuming,k.ctx);"""
        call_error = """    int status=call_client(L,nargs,results,err,ctx,k,"pcallk");
    recover_frames(L,status);
    return status;"""
        if (client.count(resume_error) != 1 or client.count(call_error) != 1
                or client.count("recover_frames(") != 2
                or client.count("if(status==LUA_YIELD) longjmp(*L->handler,3);") != 1):
            raise ValueError("review protected recovery shrink order")
        classify = """        let allocation_failed = results == -5;
        let outcome = if results < 0 {
            let error = s.get(-1);
            self.host_thrown_value(&error);
            self.raise(error)"""
        defer = """        let resetting = self.threads.closing_self();
        if results < 0
            && (resetting || !self.finalizing())
            && let Some(failure) = &mut self.threads.peer_failure
            && failure.id == self.threads.current
            && (resetting || self.debug_state.stack.len() == failure.unprotected + 1)
        {
            // lua_resume exposes the innermost failed frame. Keep its
            // stack even when it has no pending close method. A self-close
            // bypasses every protection boundary and discards that stack.
            let expose = !resetting && failure.deferred.is_empty();
            if !resetting {
                if has_record {
                    // Commit only unprotected errors. A pcall can recover and
                    // immediately reuse the record of its failed callee.
                    send(Reply::RetainFrame, failure.id as i64, &[])?;
                }
                if !expose || allocation_failed {
                    // The forwarded callee error and client_oom's own
                    // slot are not caller temporaries.
                    s.values.pop();
                }
                if failure.unprotected != failure.resume_prefix
                    && let Some(function) = self.debug_state.stack.last()
                {
                    failure.failed_calls.push(function.clone());
                }
            }
            if !resetting || !closing.is_empty() {
                let stack = std::mem::replace(s, ApiStack::new(&[], vec![])?);
                failure
                    .deferred
                    .push(super::test_api::ApiContinuation::peer(stack, closing, None));
                // Publish only after this callback committed its own row.
                // A transport error can bypass this finish entirely.
                #[cfg(target_os = "linux")]
                if !resetting
                    && failure.unprotected != failure.resume_prefix
                    && self.debug_state.require_bridge.is_some()
                {
                    self.debug_state
                        .loader_callers
                        .push(super::debug::LoaderCaller {
                            debug_index: failure.unprotected,
                            api_index: failure.deferred.len() - 1,
                            close_prefix: self.debug_state.require_closers.len(),
                        });
                }
            }
            return outcome;
        }"""
        expose = """                if !self.threads.closing_self()
                    && frame.bridge_frames.is_empty()
                    && let Some(inner) = frame.deferred.first_mut()
                {
                    inner.swap_peer_slots(&mut slots);"""
        exchange = "std::mem::swap(&mut self.slots.values, slots);"
        if (host.count(classify) != 1 or host.count(defer) != 1 or host.index(classify) >= host.index(defer)
                or rust.count(expose) != 1 or api.count(exchange) != 1):
            raise ValueError("review callback failure classification, deferred frames and exposure")
        nested_begin = """                && failure.id == id
                && self.debug_state.stack.len() == failure.unprotected + 1
            {
                failure.unprotected += 1;
                true"""
        nested_end = """            if unprotected {
                self.threads.peer_failure.as_mut().unwrap().unprotected -= 1;
            }"""
        restore_failed = """                    for function in frame.failed_calls.into_iter().rev() {
                        self.debug_state.push(function);
                    }"""
        if (host.count(nested_begin) != 1 or host.count(nested_end) != 1
                or host.index(nested_begin) >= host.index(nested_end)
                or rust.count(restore_failed) != 1 or rust.index(expose) >= rust.index(restore_failed)):
            raise ValueError("review resumed native depth and failed callback order")
        publish = """            let mut markers = vec![];
            let mut borrowed = false;
            let mut saved_close = None;
            // A call on another Lua thread can enter a native callback,
            // which can use the original lua_State again before we return.
            // Publish the caller's live stack, including its close markers,
            // and exchange it back after any reentrant writes.
            if !current {
                std::mem::swap(self.host_slots(caller), &mut s.values);
                let peer = self.peer.as_mut().unwrap();
                saved_close = peer.closing.insert(caller, std::mem::take(&mut closing));
                peer.parked.insert(
                    caller,
                    (
                        std::mem::take(&mut s.status),
                        std::mem::take(&mut s.upvalues),
                    ),
                );
                if let Some((status, cells)) = peer.parked.remove(&id) {
                    borrowed = true;
                    other.status = status;
                    other.upvalues = cells;
                }
            }
            let (stack, close) = if current {
                (&mut *s, &mut closing)
            } else {
                other.registry = Table(self.registry);
                other.values = std::mem::take(self.host_slots(id));
                self.roots.host_stack(&other);
                if let Some(v) = self.peer.as_mut().unwrap().closing.remove(&id) {
                    markers = v
                }
                (&mut other, &mut markers)
            };
"""
        restore = """            if !current {
                *self.host_slots(id) = std::mem::take(&mut other.values);
                std::mem::swap(self.host_slots(caller), &mut s.values);
                self.roots.update_host_stack(s);
                let peer = self.peer.as_mut().unwrap();
                peer.closing.insert(id, markers);
                closing = peer.closing.remove(&caller).unwrap_or_default();
                if let Some(saved) = saved_close {
                    peer.closing.insert(caller, saved);
                }
                (s.status, s.upvalues) =
                    peer.parked.remove(&caller).ok_or("missing caller frame")?;
                if borrowed {
                    peer.parked.insert(
                        id,
                        (
                            std::mem::take(&mut other.status),
                            std::mem::take(&mut other.upvalues),
                        ),
                    );
                }
            }
"""
        if host.count(publish) != 1 or host.count(restore) != 1 or host.index(publish) >= host.index(restore):
            raise ValueError("direct thread handoff changed")
        detachment = """pub(super) fn detach_scope(env: &mut Env, base: usize, closers: &mut [Slot]) {
    let mut pending = closers.iter_mut().peekable();
    for (_, cell) in Rc::make_mut(&mut env.bindings).iter_mut().skip(base) {
        let copy = Rc::new(RefCell::new(cell.borrow().clone()));
        if let Some(marker) = pending.next_if(|slot| Rc::ptr_eq(slot, cell)) {
            *marker = copy.clone();
        }
        *cell = copy;
    }
}"""
        if (ROOT / "src/locals.rs").read_text(encoding="utf8").count(detachment) != 1:
            raise ValueError("review detached binding and close marker order")
        vm_source = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        registration = (
            """    fn bind(&mut self, name: &str, value: Value) {
        let slot = Rc::new(RefCell::new(value));
        // Share the spelling across debug bindings, lexical scopes and
        // captured maps. Shadowing still creates an independent cell.
        let name: Rc<str> = Rc::from(name);
        Rc::make_mut(&mut self.bindings).push((name.clone(), slot.clone()));
        self.locals.insert(name, slot);
    }""",
            """                for (i, name) in names.iter().enumerate() {
                    env.bind(name, at(&values, i));
                    if closing == Some(i) {
                        env.closing = true;
                        closers.push(env.locals[name.as_str()].clone());
                    }
                }""",
            """                Stmt::Label(_) => seen_label = true,
                _ if seen_label => {
                    let names = match stmt {
                        Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => names.as_slice(),
                        Stmt::LocalFunction(name, _) => std::slice::from_ref(name),
                        _ => &[],
                    };
                    for name in names {
                        let old = env.locals.get(name.as_str()).cloned();
                        bindings.push((pc, closers.len(), name, old));
                    }
                }
                _ => {}
            }""",
            """                        let index = bindings.partition_point(|entry| entry.0 < target);
                        if let Some(&(_, depth, _, _)) = bindings.get(index) {
                            if depth < closers.len() {
                                let base = env
                                    .bindings
                                    .len()
                                    .checked_sub(bindings.len() - index)
                                    .ok_or("invalid goto binding depth")?;
                                self.leave_block(
                                    env,
                                    base,
                                    closers.split_off(depth),
                                    Ok(Flow::Continue),
                                )?;
                            }
                            for (_, _, name, old) in bindings.drain(index..).rev() {
                                Rc::make_mut(&mut env.bindings).pop();
                                if let Some(slot) = old {
                                    env.locals.insert(Rc::from(name.as_str()), slot);
                                } else {
                                    env.locals.remove(name.as_str());
                                }
                            }
                            env.closing = inherited_close || !closers.is_empty();""",
        )
        if any(vm_source.count(fragment) != 1 for fragment in registration):
            raise ValueError("review close marker registration and goto split")
    if name == "writes_register":
        opcode = (ROOT / "src/opcode.rs").read_text(encoding="utf8")
        names = re.findall(r'^    (\w+) => "[A-Z0-9]+",$', opcode, re.M)
        model, = re.findall(r"enum Opcode \{([^}]+)\}", verus)
        if len(names) != 85 or names != re.findall(r"\w+", model):
            raise ValueError("review register writer opcode list")
        if rust.count("let writes = writes_register(op, ins.a(), ins.b(), reg);") != 1:
            raise ValueError("review register writer operands")
    if name == "number_step":
        for variant in ("Numeral", "NumberStep"):
            declaration, = re.findall(rf"^enum {variant} \{{.*?^\}}$", rust, re.S | re.M)
            if verus.count(indent(declaration, "    ")) != 1:
                raise ValueError(f"{variant} declaration differs from the scanner proof")
    if name == "file_mode":
        annotated = """        while i < mode.len()
            invariant
                access(mode@),
                1<=core<=2,
                core==access_width(mode@),
                core<=i<=mode.len(),
                binary_tail(mode@,core as int)==binary_tail(mode@,i as int),
            decreases mode.len()-i,
        {
            assert(binary_tail(mode@,i as int)==(mode@[i as int]==0 ||
                (mode@[i as int]==98 && binary_tail(mode@,i+1))));
"""
        if verus.count(annotated) != 1:
            raise ValueError("file mode proof annotations changed")
        verus = verus.replace(annotated, "        while i < mode.len() {\n")
    if name == "number_span":
        annotated = """        while end < data.len()
            invariant
                start<=end<=data.len(),
                end-start<=200,
                prefix(data@,end as int)==Some((state,start as int)),
            decreases data.len()-end,
        {
            assert(prefix(data@,end+1)==match step(state,end-start,data@[end as int]) {
                NumberStep::Space => Some((state,start+1)),
                NumberStep::Take(next) => Some((next,start as int)),
                _ => None,
            });
"""
        if verus.count(annotated) != 1:
            raise ValueError("number scanner loop annotations changed")
        verus = verus.replace(annotated, "        while end < data.len() {\n")
    if name == "live_registers":
        loop = """        while i < live.len()
            invariant
                i <= live.len(),
                used <= i,
                used == occupied(live@, i as nat),
            decreases live.len()-i,
        {"""
        if verus.count(loop) != 1:
            raise ValueError("review lexical register scan invariant")
        verus = verus.replace(loop, "        while i < live.len() {")
    if name == "list_field":
        compact = "".join(rust.split())
        for site in (
            "letfree=constructor_room(base,scope.hidden_registers,&self.bindings[scope.base..])",
            "letbatch=constructor_batch(free);letmutpending=0;",
            "letnext=base+pending;",
            "letlist=key.is_none();letvalue=self.with_expression_slots(next,|p|p.expr(0))?;",
            "iflist{pending=list_field(free,batch,pending)",
        ):
            if compact.count(site) != 1:
                raise ValueError("review constructor prefix or SETLIST batch accounting")
        emit = "".join((ROOT / "src/codegen.rs").read_text().split())
        if emit.count("letbatch=crate::compiler::constructor_batch(255-(dest+1));") != 1:
            raise ValueError("review emitter constructor batch capacity")
    if name == "parser_advance":
        compact = "".join(rust.split())
        for site in (
            "letSome(next)=parser_advance(depth,extra)else{",
            "letdepth=self.parser_depth;whileself.peek()==&Token::Sym(\"..\"){self.parser_enter(1)?;self.take();",
            "self.parser_enter(1)?;whileself.eat(\";\"){}",
            "letdepth=self.parser_enter(names.len())?;",
            "next=self.prefix(true)?;let_=self.parser_enter(1)?;",
            "letdepth=self.parser_enter(1)?;letfirst=self.position;",
            "letdepth=self.parser_enter(1)?;letmutbody=Vec::new();",
        ):
            if compact.count(site) != 1:
                raise ValueError("review projected Lua parser call depth")
        if compact.count("self.parser_depth=depth;") != 6:
            raise ValueError("review parser call-depth restoration")
        vm = "".join((ROOT / "src/vm.rs").read_text().split())
        if (vm.count("constNATIVE_LIMIT:usize=200;") != 1 or
                vm.count("crate::compiler::parse_runtime(data,Some(label.clone()),"
                         "self.depth<10,self.test_heap.is_some(),"
                         "Some(self.native_depth+self.sync_dispatches),)") != 1):
            raise ValueError("review protected parser native entry depth")
    if name == "native_call_full":
        if (verus.count("const NATIVE_LIMIT: usize = 200;") != 1
                or rust.count("const NATIVE_LIMIT: usize = 200;") != 1
                or rust.count("native_call_full(self.native_depth, self.sync_dispatches)") != 5
                or rust.count("let result = if native_call_full(self.native_depth, self.sync_dispatches)") != 1):
            raise ValueError("review native admission threshold and reader boundary")
    if name == "binding_space":
        compact = "".join(rust.split())
        if compact.count("self.register_exprs(0,None)?") != 5:
            raise ValueError("review return, initializer, assignment and iterator register lists")
        for site in (
            "letlive=&self.bindings[scope.base..];binding_space(limit,scope.hidden_registers,slots,live)",
            "hidden_registers:usize::from(vararg.as_deref()==Some(\"\")),",
            ".push(Binding::Local(name.clone(),LocalKind::Vararg));",
            "ifself.has_registers(200,extra){",
            "letscope=self.scopes.last().unwrap_or(&self.main_scope);letlive=&self.bindings[scope.base..];",
            "letlive=self.expression_slots+preceding;",
            "letvalue=self.with_expression_slots(live,|p|p.expr(precedence))?;",
            "parts.push(self.concat_operand(left,parts.len())?);",
            "letlive=self.expression_slots+usize::from(self.operand_temporary(&lhs));",
            "letrhs=self.with_expression_slots(live,|p|p.expr(right))?;",
            "ifself.register_overflow(slots){",
            "letprefix=self.expression_slots+prefix;",
            "self.with_expression_slots(prefix,|p|p.expr(0))?",
            "self.with_expression_slots(slots,|p|p.expr(0))?",
            "self.expression_slots=0;",
            "(self.loops,self.vararg,self.expression_slots)=old;",
            "self.register_exprs(prefix,Some(line))",
            "letto=self.with_expression_slots(1,|p|p.expr(0))?;",
            "self.with_expression_slots(2,|p|p.expr(0))?",
        ):
            if compact.count(site) != 1:
                raise ValueError("review declaration slots, hidden arguments and binding-space limits")
    if name == "vararg_adjustment":
        emitter = "".join((ROOT / "src/codegen.rs").read_text().split())
        check = "ifmatches!(name,Return|Tailcall)&&c!=vararg_adjustment(p.flags,p.num_params){"
        if ("".join(rust.split()).count(check) != 1
                or emitter.count("constPF_VAHID:u8=1;") != 1
                or emitter.count("crate::validate::vararg_adjustment(self.proto.flags,self.proto.num_params)") != 1
                or emitter.count("self.emit_k(Op::Return,base,count,self.return_adjustment(),true)") != 1
                or emitter.count("self.emit_call(call,base,argc,self.return_adjustment(),true)") != 1):
            raise ValueError("review return and tail-call frame adjustment")
    if name == "vararg_register":
        uses = """        Vararg => {
            span(a, c.saturating_sub(1))?;
            vararg_register(p.flags, p.num_params, b, Some(ins.k()))?;
        }
        Getvarg => {
            reg(a)?;
            reg(b)?;
            reg(c)?;
            vararg_register(p.flags, p.num_params, b, None)?;
        }"""
        if (rust.count(uses) != 1 or rust.count("const HIDDEN_ARGS: u8 = 1;") != 1
                or rust.count("const TABLE_ARGS: u8 = 2;") != 1):
            raise ValueError("review vararg descriptor flags and operand validation order")
    if name == "valid_captures":
        annotated = """        while i < items.len()
            invariant
                i<=items.len(),
                forall |j:int| 0<=j<i ==> fits(#[trigger] items@[j],registers,inherited),
            decreases items.len()-i,
        {
"""
        if verus.count(annotated) != 1:
            raise ValueError("capture iteration changed")
        verus = verus.replace(annotated, "        while i < items.len() {\n")
    if name == "instruction_width":
        scan = """    let mut pc = 0;
    let mut open = None;
    while pc < p.code.len() {
        let word = Instruction(p.code[pc]);
        open = advance_top(open, word).map_err(|err| {
            if err == "invalid opcode" {
                err.to_owned()
            } else {
                format!("instruction {pc}: {err}")
            }
        })?;
        check_op(p, pc).map_err(|err| format!("instruction {pc}: {err}"))?;
        verify_edges(&p.code, pc).map_err(|err| format!("instruction {pc}: {err}"))?;
        let width = instruction_width(&p.code, pc)
            .ok_or_else(|| format!("instruction {pc}: invalid instruction width"))?;
        if needs_successor(word.0) && pc + width >= p.code.len() {
            return Err(format!("instruction {pc}: missing fallthrough instruction"));
        }
        pc += width;
    }
"""
        if rust.count(scan) != 1:
            raise ValueError("review validator PC advance and open-list scan")
    if name == "load_splits":
        parts = """                    let (label, flags) = load_splits(data.len(), a, b)?;
                    let mode = if b < 0 {
                        Nil
                    } else {
                        Value::bytes(data.split_off(flags))
                    };
                    let name = (a >= 0).then(|| Value::bytes(data.split_off(label)));
                    let source = Value::bytes(data);
                    let name = name.unwrap_or_else(|| source.clone());
                    (source, name, mode)
                };"""
        if rust.count(parts) != 1:
            raise ValueError("review loadbuffer mode, name and source ownership")
    if name == "extra_index":
        vm = "".join((ROOT / "src/vm.rs").read_text().split())
        regs = "".join((ROOT / "src/bytevm.rs").read_text().split())
        compact = "".join(rust.split())
        for code, expression in (
            (vm, "letkey=Key::new(self.one(env,key)?);locals::extra_field(values.as_ref(),key)"),
            (regs, "letvalue=extra_field(extra,Key::new(r.read(c)?));r.write(a,value)?;"),
            (compact, "extra_index(i,values.len()).map_or(Value::Nil,|offset|values[offset].clone())"),
            (compact, "Some(Key::Bytes(name))ifextra_count_key(name.as_slice())=>"),
        ):
            if code.count(expression) != 1:
                raise ValueError("review normalized key and live extra lookup")
    if name == "vararg_space":
        compact = "".join(rust.split())
        if (compact.count("ifwanted.is_none()&&!vararg_space(self.vararg_top(live),count){") != 1
                or compact.count("used+=frame.caller_slots(source);") != 1):
            raise ValueError("review open vararg capacity and stack projection")
    if name == "vararg_width":
        compact = "".join(rust.split())
        if any(compact.count(edge) != count for edge, count in (
            ("self.fixed_list(env,exprs,targets.len())?", 1),
            ("self.fixed_list(env,exprs,names.len())?", 2),
            ("self.fixed_list(env,exprs,4)?", 1),
            ("letSome((last@Expr::Vararg,prefix))=exprs.split_last()else{", 1),
            ("letwanted=Some(vararg_width(count,prefix.len()));", 1),
            ("self.eval_width(env,last,wanted)", 2),
            ("self.eval_width(env,expr,None)", 1),
        )):
            raise ValueError("review fixed-width and open vararg consumers")
    if name == "vararg_count":
        compact = "".join(rust.split())
        uses = (
            'env.bind(name,value);letslot=env.locals.get(name).ok_or("missingvarargbinding")?;'
            'env.varargs=Varargs::Named(slot.clone());',
            'Varargs::Named(slot)=>at(&self.expand_varargs(slot.borrow().clone(),Some(1),env.bindings.len())',
            'Varargs::Named(slot)=>vm.expand_varargs(slot.borrow().clone(),wanted,env.bindings.len())',
            'letid=table_id(value)?;letcount=matchself.get_literal(id,b"n"){'
            'Value::Int(n)=>vararg_count(n,wanted),_=>None,}',
            'Ok((1..=count).map(|i|self.get(id,Value::Int(iasi64))).collect())',
        )
        gc = "".join((ROOT / "src/gc.rs").read_text().split())
        regs = "".join((ROOT / "src/bytevm.rs").read_text().split())
        if (any(compact.count(edge) != 1 for edge in uses)
                or gc.count("self.slots.extend(env.bindings.iter().map(|(_,s)|s.clone()));") != 1
                or regs.count("self.expand_varargs(r.read(b)?,c.checked_sub(1),usize::from(p.max_stack))") != 1):
            raise ValueError("review live named vararg slots, roots and raw reads")
    if name == "selector_prefix":
        split = """                let Some(start) = selector_prefix(i, args.len()) else {
                    return self.base_failure(name, args, 1, None, "index out of range");
                };
                return Ok(args.split_off(start));"""
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        if rust.count(split) != 1 or debug.count("super::selector_prefix(i, n).unwrap_or(0)") != 1:
            raise ValueError("review select result split and return-hook offset")
    if name == "select_offset":
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        tail = """    fn select_tail(&self, index: &Value, len: usize, tail: &[Value]) -> Option<Values> {
        if self.debug_state.hook_enabled
            || self.budget.is_some()
            || self.test_heap.is_some()
            || self.depth >= 16
        {
            return None;
        }
        match index {
            Value::Bytes(s) if s.starts_with(b"#") => Some(vec![Value::Int(len as i64)]),
            Value::Int(i) => Some(tail[select_offset(*i, len, tail.len())?..].to_vec()),
            _ => None,
        }
    }"""
        view = """    fn tail(&self) -> &[Value] {
        &self.buffer[self.prefix..]
    }

    fn len(&self) -> usize {
        self.holes + self.tail().len()
    }"""
        expand = """    fn expand(&mut self) {
        if self.holes != 0 {
            let len = self.len();
            self.buffer.resize(len, Value::Nil);
            self.buffer.rotate_right(self.holes);
            self.holes = 0;
        }
    }"""
        overwrite = """    fn overwrite(&mut self, tail: &[Value], holes: usize) {
        self.known_nils = 0;
        if self.len() > tail.len() {
            self.expand();
            self.buffer[self.prefix..][..tail.len()].clone_from_slice(tail);
        } else {
            self.prefix = 0;
            self.holes = holes;
            self.buffer.clear();
            self.buffer.extend_from_slice(&tail[holes..]);
        }
    }"""
        spill = """    fn select(&mut self, vm: &Lua, index: &Value, len: usize, used: usize) -> Option<Values> {
        let (_, keep) = split_holes(used, self.holes);
        let tail = self.tail().get(..keep)?;
        let values = vm.select_tail(index, len, tail);
        if values.is_some() || self.holes == 0 {
            return values;
        }
        self.expand();
        vm.select_tail(index, len, self.tail().get(..used)?)
    }
}"""
        dispatch = """                    if name == Opcode::Call
                        && b == 0
                        && matches!(callee, Value::Native("select"))
                        && a + 1 < r.regs.len()
                        && end > r.regs.len()
                        && let Some(values) =
                            r.spill
                                .select(self, &r.read(a + 1)?, end - a - 2, end - r.regs.len())
                    {
                        r.spill.truncate(end - r.regs.len());
                        r.store_owned(a, c, values)?;
                        r.refresh(self);
                        continue;
                    }"""
        if (rust.count(tail) != 1 or
                any(bytevm.count(s) != 1 for s in (view, expand, overwrite, spill, dispatch))):
            raise ValueError("review open select guards, projection and expanded retry")
    if name == "concat_window":
        save = """    fn save_concat(&mut self, start: usize, end: usize) -> Result<()> {
        self.concat = Some(concat_window(start, end).ok_or("invalid concat window")?);
        Ok(())
    }"""
        if rust.count(save) != 1 or rust.count("concat: Option<(u16, u16)>,") != 1:
            raise ValueError("review pending concat bounds and storage")
    if name == "metamethod_site":
        evaluate = """    fn evaluate_visible(
        &mut self,
        op: Operation,
        dest: Destination,
        debug: &mut super::debug::DebugState,
    ) -> Result<Option<Step>> {
        if let Operation::Call(_, _, event) = &op {
            // Metamethods run above the caller frame, except CONCAT
            // which uses the current right edge of its shrinking run.
            let pair = match (&dest, *event) {
                (Destination::Register(left), "concat") => Some(*left),
                _ => None,
            };
            let (pc, limit) =
                metamethod_site(self.pc, usize::from(self.function.proto.max_stack), pair);
            if let Some(locals) = debug.locals.last_mut() {
                locals.registers(&self.function, pc, &self.regs, self.varargs.as_ref(), limit);
            }
            debug.byte_line(self.function.clone(), pc);
        }
        self.evaluate(op, dest)
    }"""
        registers = "".join(rust.split())
        if (rust.count(evaluate) != 1
                or registers.count("r.evaluate_visible(") != 7
                or registers.count("r.evaluate_visible(operation,Destination::Register(a),&mutself.debug_state,)?") != 2
                or registers.count("r.evaluate_visible(op,Destination::Register(target),&mutself.debug_state)?") != 1
                or registers.count("r.evaluate_visible(value,Destination::Register(a),&mutself.debug_state)?") != 1
                or registers.count("r.evaluate_visible(operation,Destination::Test(ins.k()),&mutself.debug_state,)?") != 1):
            raise ValueError("review register visibility before a metamethod call")
    if name == "concat_pair":
        meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        scan = """    pub(super) fn concat_run(
        &mut self,
        base: usize,
        end: usize,
        read: impl Fn(usize) -> Result<Value>,
    ) -> Result<Option<(usize, Value)>> {
        if end - base < 3 {
            return Ok(None);
        }
        let mut start = end;
        let mut len = 0usize;
        let mut numbers = Vec::new();
        while start > base {
            let text = match read(start - 1)? {
                Value::Bytes(text) => text,
                n @ (Value::Int(_) | Value::Float(_)) => {
                    let text = std::rc::Rc::new(render(&n));
                    numbers.push((start - 1, text.clone()));
                    text
                }
                _ => break,
            };
            if start >= end - 1 && text.is_empty() {
                #[cfg(feature = "c-host")]
                let external = self.peer.as_ref().is_some_and(|p| p.is_external(&text));
                #[cfg(not(feature = "c-host"))]
                let external = false;
                if !external {
                    return Ok(None);
                }
            }
            len = len
                .checked_add(text.len())
                .ok_or("string length overflow")?;
            start -= 1;
        }
        if end - start < 3 {
            return Ok(None);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        for (_, text) in &numbers {
            self.host_concat_operand(&Value::Bytes(text.clone()))?;
        }
        let mut out = crate::stdlib::string_buffer(len, |n| self.test_alloc(n))?;
        for i in start..end {
            let text = if let Some((_, text)) = numbers.pop_if(|(at, _)| *at == i) {
                text
            } else if let Value::Bytes(text) = read(i)? {
                text
            } else {
                return Err("invalid concat operand".into());
            };
            out.extend_from_slice(&text);
        }
        let value = Value::bytes(out);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_concat_result(&value)?;
        Ok(Some((start, value)))
    }"""
        registers = """            if let Some((start, end)) = r.concat.take() {
                let (start, end) = (usize::from(start), usize::from(end));
                if end - start > 2
                    && let Some((first, value)) = self.concat_run(start, end, |i| r.read(i))?
                {
                    if let Value::Bytes(data) = &value {
                        self.collector.charge(data.len().saturating_add(24));
                    }
                    r.write(first, value)?;
                    if first > start {
                        r.save_concat(start, first + 1)?;
                    }
                    continue;
                }
                let (left, right, more) = concat_pair(start, end);
                if more {
                    r.save_concat(start, right)?;
                }
                let lhs = r.read(left)?;
                let bad = match lhs {
                    Value::Int(_) | Value::Float(_) | Value::Bytes(_) => right,
                    _ => left,
                };
                let operation = self
                    .prepare_binary("..", lhs, r.read(right)?)
                    .map_err(|err| {
                        // Allocation failures carry the original error object.
                        // Only operand errors need a register name and location.
                        if err.starts_with("attempt to concatenate ") {
                            self.register_error(r, bad, err)
                        } else {
                            err
                        }
                    })?;
                // Temporary strings must advance incremental GC even if
                // this loop creates no tables or closures.
                if let Operation::Ready(Value::Bytes(data)) = &operation {
                    self.collector.charge(data.len().saturating_add(24));
                }
                if let Some(step) = r.evaluate_visible(
                    operation,
                    Destination::Register(left),
                    &mut self.debug_state,
                )? {
                    return Ok(step);
                }
                continue;
            }"""
        opcode = (ROOT / "src/opcode.rs").read_text(encoding="utf8")
        validate = (ROOT / "src/validate.rs").read_text(encoding="utf8")
        table = (ROOT / "src/table.rs").read_text(encoding="utf8")
        names = re.findall(r'^    (\w+) => "[A-Z0-9]+",$', opcode, re.M)
        if len(names) != 85 or names[53] != "Concat":
            raise ValueError("review CONCAT wire tag")
        concat = (ROOT / "verification/concat.rs").read_text(encoding="utf8")
        for field, shift in (("a", 7), ("b", 16)):
            expression = f"((self.0 >> {shift}) & 255) as usize"
            if (f"pub const fn {field}(self) -> usize {{\n        {expression}\n    }}" not in opcode
                    or concat.count(expression) != 1):
                raise ValueError("review CONCAT operand decoding")
        admit = """        Concat => {
            if b < 2 {
                return Err("concatenation needs at least two values".into());
            }
            span(a, b)?;
        }"""
        install = """                Opcode::Concat => {
                    if b < 2 {
                        return Err("missing concat operands".into());
                    }
                    r.save_concat(a, a + b)?;
                }"""
        read_write = """    fn reg(&self, n: usize) -> Result<&Slot> {
        self.regs.get(n).ok_or_else(|| "invalid register".into())
    }

    fn read(&self, n: usize) -> Result<Value> {
        Ok(self.reg(n)?.borrow().clone())
    }

    fn write(&self, n: usize, v: Value) -> Result<()> {
        self.reg(n)?.replace(v);
        Ok(())
    }"""
        pair = """    pub(super) fn prepare_binary(&mut self, op: &str, a: Value, b: Value) -> Result<Operation> {
        let number = |v: &Value| matches!(v, Value::Int(_) | Value::Float(_));
        let stringlike = |v: &Value| number(v) || matches!(v, Value::Bytes(_));
        if op == ".." && stringlike(&a) && stringlike(&b) {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            let (b, a) = if self.peer.is_some() {
                let mut convert = |v: Value| -> Result<Value> {
                    if !number(&v) {
                        return Ok(v);
                    }
                    let text = Value::bytes(render(&v));
                    self.host_concat_operand(&text)?;
                    Ok(text)
                };
                (convert(b)?, convert(a)?)
            } else {
                (b, a)
            };
            // A short empty string preserves the other operand, including
            // an external string's owner. External empties are long strings.
            #[cfg(feature = "c-host")]
            if let (Value::Bytes(x), Value::Bytes(y), Some(peer)) = (&a, &b, &self.peer) {
                if y.is_empty() && !peer.is_external(y) {
                    return Ok(Operation::Ready(a));
                }
                if x.is_empty() && !peer.is_external(x) {
                    return Ok(Operation::Ready(b));
                }
            }
            let left = super::table::as_string(&a)?;
            let right = super::table::as_string(&b)?;
            let len = left
                .len()
                .checked_add(right.len())
                .ok_or("string length overflow")?;
            let mut out = crate::stdlib::string_buffer(len, |n| self.test_alloc(n))?;
            out.extend_from_slice(&left);
            out.extend_from_slice(&right);
            let value = Value::bytes(out);
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            self.host_concat_result(&value)?;
            return Ok(Operation::Ready(value));
        }"""
        fetch = """            let ins = r.fetch()?;
            let name = ins.opcode()?;
            let (a, b, c) = (ins.a(), ins.b(), ins.c());"""
        ready = """            Operation::Ready(v) => {
                self.complete(dest, v)?;
                Ok(None)
            }"""
        if (validate.count(admit) != 1 or "if !register_span(base, len, top) {" not in validate
                or any(block not in rust for block in (install, read_write, fetch, ready,
                    "fetch_word(&self.function.proto.code, &mut self.pc)",
                    "Destination::Register(reg) => self.write(reg, value),"))
                or meta.count(pair) != 1
                or "Value::Bytes(bytes) => Ok(std::borrow::Cow::Borrowed(bytes))," not in table):
            raise ValueError("review CONCAT validation, fetch and ready register write")
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        host_prepare = """    #[cfg(target_os = "linux")]
    fn host_concat_convert(&mut self, slot: &mut Value) -> Result<bool> {
        match slot {
            Bytes(_) => Ok(true),
            Int(_) | Float(_) => {
                let converted = Value::bytes(render(slot));
                self.host_concat_operand(&converted)?;
                *slot = converted;
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    #[cfg(target_os = "linux")]
    fn host_concat_prepare(&mut self, values: &mut [Value], base: usize) -> Result<()> {
        let end = values.len();
        let left = end - 2;
        let right = end - 1;
        // A non-stringlike left operand reaches __concat with both
        // original values. Otherwise convert the right operand first.
        if !matches!(values[left], Bytes(_) | Int(_) | Float(_))
            || !self.host_concat_convert(&mut values[right])?
        {
            return Ok(());
        }
        let empty = |value: &Value| {
            matches!(value, Bytes(text)
                if text.is_empty() && !self.peer.as_ref().unwrap().is_external(text))
        };
        let start = if empty(&values[left]) || empty(&values[right]) {
            left
        } else {
            base
        };
        for slot in values[start..right].iter_mut().rev() {
            if !self.host_concat_convert(slot)? {
                break;
            }
        }
        Ok(())
    }"""
        host_callback = """    fn host_finish_operator(
        &mut self,
        s: &mut ApiStack,
        operation: super::meta::Operation,
    ) -> Result<Value> {
        if let super::meta::Operation::Ready(value) = operation {
            return Ok(value);
        }
        self.with_host_caller_slots(s, |vm| operation.finish(vm))
    }

    #[inline(never)]
    fn with_host_caller_slots<T>(
        &mut self,
        s: &mut ApiStack,
        run: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        self.with_host_slot_view(s, |vm, _| run(vm))
    }

    fn with_host_slot_view<T>(
        &mut self,
        s: &mut ApiStack,
        run: impl FnOnce(&mut Self, Option<&super::locals::Bindings>) -> Result<T>,
    ) -> Result<T> {
        let Some(index) = self
            .debug_state
            .locals
            .len()
            .checked_sub(1)
            .filter(|&index| {
                s.status != "HOOK"
                    && self
                        .debug_state
                        .stack
                        .get(index)
                        .is_some_and(|f| self.native_target(f))
            })
        else {
            // The C main frame has no visible caller. A hook may run on
            // a Lua frame whose registers already have their own view.
            // Root just the remaining row after moving the operands.
            self.roots.update_host_stack(s);
            return run(self, None);
        };
        let mark = self.roots.mark();
        let name = Rc::<str>::from("(C temporary)");
        let slots: super::locals::Bindings = Rc::new(
            s.values
                .iter_mut()
                .map(|value| {
                    let slot = Rc::new(RefCell::new(std::mem::replace(value, Nil)));
                    self.roots.slot(&slot);
                    (name.clone(), slot)
                })
                .collect(),
        );
        let previous =
            std::mem::replace(&mut self.debug_state.locals[index].bindings, slots.clone());
        self.roots.clear_host_stack(s);
        // The collector can now read the caller directly from the
        // debug view instead of the saved direct-call projection.
        if let Some(peer) = &mut self.peer {
            for (thread, depth, value) in &mut peer.call_roots {
                if *thread == self.threads.current && *depth == index + 1 {
                    *value = Nil;
                }
            }
        }
        let result = run(self, Some(&slots));
        for (value, (_, slot)) in s.values.iter_mut().zip(slots.iter()) {
            *value = slot.borrow().clone();
        }
        if let Some(frame) = self.debug_state.locals.get_mut(index) {
            frame.bindings = previous;
        }
        self.roots.restore(mark);
        self.roots.update_host_stack(s);
        result
    }

    // Keep pending close targets live. A later slot can change the value
    // of an earlier one through lua_setlocal before its turn to close.
    fn host_close_slots(&mut self, s: &mut ApiStack, closing: Vec<usize>) -> Result<()> {
        let targets: Vec<_> = closing
            .into_iter()
            .map(|i| (i - 1, s.get(i as i64)))
            .collect();
        // luaF_close runs each method through one more native call.
        self.with_native_call(|vm| {
            vm.with_host_slot_view(s, |vm, slots| {
                if let Some(slots) = slots {
                    let cells = targets
                        .into_iter()
                        .map(|(i, _)| slots[i].1.clone())
                        .collect();
                    vm.unwind(cells, Ok(()))
                } else {
                    vm.unwind(targets.into_iter().map(|(_, v)| v).collect(), Ok(()))
                }
            })
        })
    }"""
        host_stack = """    fn host_concat(&mut self, s: &mut ApiStack, count: usize) -> Result<()> {
        let base = s.values.len().checked_sub(count).ok_or("missing values")?;
        if count == 0 {
            let value = bytes("");
            #[cfg(target_os = "linux")]
            self.host_string_result(&value)?;
            s.values.push(value);
        }
        while s.values.len() - base > 1 {
            #[cfg(target_os = "linux")]
            self.host_concat_prepare(&mut s.values, base)?;
            if let Some((start, value)) =
                self.concat_run(base, s.values.len(), |i| Ok(s.values[i].clone()))?
            {
                s.values.truncate(start);
                s.values.push(value);
            } else {
                let operation = self.prepare_binary("..", s.get(-2), s.get(-1))?;
                let value = match operation {
                    super::meta::Operation::Ready(value) => value,
                    operation => self.host_finish_operator(s, operation)?,
                };
                s.values.truncate(s.values.len() - 2);
                s.values.push(value);
            }
        }
        Ok(())
    }"""
        host_length = """            "len" => {
                let operation = self.prepare_unary("#", x)?;
                let value = self.host_finish_operator(s, operation)?;
                s.values.push(value);
            }"""
        host_index = """            "get" | "rawget" | "set" | "rawset" | "setfield" | "geti" | "rawgeti" | "seti"
            | "rawseti" => {
                // A failed lua_resume exposes the operands in their
                // original order. Integer keys never occupy a stack slot.
                let set = matches!(op, "set" | "rawset" | "setfield" | "seti" | "rawseti");
                let integer_key = op.ends_with('i');
                let consumed = usize::from(set) + usize::from(!integer_key);
                let base = s
                    .values
                    .len()
                    .checked_sub(consumed)
                    .ok_or("stack underflow")?;
                let key = if integer_key {
                    Int(b)
                } else if op == "setfield" {
                    s.get(-1)
                } else {
                    s.values[base].clone()
                };
                let table = if a == 0 { self.host_globals() } else { x };
                if set {
                    let value = s.get(if op == "setfield" { -2 } else { -1 });
                    if op.starts_with("raw") {
                        self.raw_set(table_id(table)?, Key::writable(key)?, value, integer_key)?
                    } else {
                        let operation = self.assign_op(table.clone(), key, value);
                        if operation.is_err()
                            && let Some(anchor) = self.slow_set_anchor(&table)
                        {
                            s.values.push(anchor);
                        }
                        self.host_finish_operator(s, operation?)?;
                    }
                    s.values.truncate(base);
                } else {
                    let v = if op.starts_with("raw") {
                        self.get(table_id(table)?, key)
                    } else {
                        let operation = self.lookup_op(table, key)?;
                        self.host_finish_operator(s, operation)?
                    };
                    n = kind(&v);
                    s.values.truncate(base);
                    s.values.push(v);
                }
            }"""
        host_compare = """            "eq" | "lt" | "le" => {
                if s.valid(a) && s.valid(b) {
                    let operation = self.prepare_binary(
                        match op {
                            "eq" => "==",
                            "lt" => "<",
                            _ => "<=",
                        },
                        x,
                        s.get(b),
                    )?;
                    n = i64::from(truth(&self.host_finish_operator(s, operation)?));
                }
            }"""
        host_arithmetic = """            "arith" => {
                let op = *[
                    "+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>", "-", "~",
                ]
                .get(a as usize)
                .ok_or("invalid operator")?;
                if a >= 12 {
                    // lua_arith duplicates the unary operand before dispatch.
                    s.values.push(s.get(-1));
                }
                let base = s.values.len().checked_sub(2).ok_or("stack underflow")?;
                let operation = if a >= 12 {
                    self.prepare_unary(op, s.get(-1))?
                } else {
                    self.prepare_binary(op, s.get(-2), s.get(-1))?
                };
                let v = self.host_finish_operator(s, operation)?;
                s.values.truncate(base);
                s.values.push(v);
            }"""
        if host.count(host_stack) != 1 or host.count(host_prepare) != 1:
            raise ValueError("review C stack concatenation and empty result")
        gc = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        host_root_rows = """    // Root an API row until the request ends or a callback needs to
    // edit it. Only the shared cells are roots during that callback.
    #[cfg(feature = "c-host")]
    pub(super) fn host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        self.host_stacks.push(HostStackRoots {
            stack: std::ptr::from_ref(stack),
            objects: stack.values.iter().filter_map(Object::from_value).collect(),
        });
    }

    #[cfg(feature = "c-host")]
    pub(super) fn clear_host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        let identity = std::ptr::from_ref(stack);
        for roots in self
            .host_stacks
            .iter_mut()
            .filter(|roots| roots.stack == identity)
        {
            roots.objects.clear();
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn update_host_stack(&mut self, stack: &super::test_stack::ApiStack) {
        let identity = std::ptr::from_ref(stack);
        for roots in self
            .host_stacks
            .iter_mut()
            .filter(|roots| roots.stack == identity)
        {
            roots.objects.clear();
            roots
                .objects
                .extend(stack.values.iter().filter_map(Object::from_value));
        }
    }"""
        if (gc.count(host_root_rows) != 1
                or gc.count("self.host_stacks.truncate(mark.host_stacks);") != 2
                or gc.count("host_stacks: self.host_stacks.len(),") != 1
                or host.count("self.roots.host_stack(s);") != 2
                or host.count("self.roots.host_stack(&other);") != 1):
            raise ValueError("review host root registrations, update and scope rollback")
        locals_rs = (ROOT / "src/locals.rs").read_text(encoding="utf8")
        finish = """    pub(super) fn finish(self, vm: &mut Lua) -> Result<Value> {
        match self {
            Self::Ready(v) => Ok(v),
            Self::Call(f, args, event) => {
                Ok(at(&vm.call_named(f, args, Some((event, "metamethod")))?, 0))
            }
        }
    }"""
        if (any(host.count(block) != 1 for block in (host_callback, host_length, host_arithmetic, host_compare, host_index))
                or meta.count(finish) != 1
                or gc.count("self.slots.push(slot.clone());") != 1
                or gc.count("for slot in &self.slots {\n            visit(&slot.borrow());") != 1
                or gc.count("self.slots.truncate(mark.slots);") != 1
                or locals_rs.count("let Some((name, slot)) = frame.bindings.get(index) else {") != 1
                or locals_rs.count("""        let value = if let Some(v) = replacement {
            slot.replace(v);
            None
        } else {
            Some(slot.borrow().clone())
        };""") != 1):
            raise ValueError("review C operator shared bindings, GC roots and writeback")
        client = (ROOT / "c-host/client.c").read_text(encoding="utf8")
        ops = (ROOT / "src/ops.rs").read_text(encoding="utf8")
        if (client.count('int lua_compare(lua_State *L,int a,int b,int op) { return R(op==LUA_OPEQ?"eq":op==LUA_OPLT?"lt":"le",a,b); }') != 1
                or ops.count("pub fn truth(v: &Value) -> bool {\n    !matches!(v, Nil | Bool(false))\n}") != 1
                or host.count("let x = s.get(a);\n        let mut n = 0;\n        let mut payload = vec![];") != 1):
            raise ValueError("review comparison selection, false default and truth conversion")
        client_index = """int lua_getglobal(lua_State *L,const char *k) { push_field_key(L,k); return R("get",0,0); }
void lua_setglobal(lua_State *L,const char *k) { push_field_key(L,k);R("setfield",0,0); }
int lua_gettable(lua_State *L,int i) { return R("get",i,0); }
int lua_rawget(lua_State *L,int i) { return R("rawget",i,0); }
void lua_settable(lua_State *L,int i) { R("set",i,0); }
void lua_rawset(lua_State *L,int i) { R("rawset",i,0); }
int lua_getfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);push_field_key(L,k);return lua_gettable(L,i);
}
void lua_setfield(lua_State *L,int i,const char *k) {
    i=lua_absindex(L,i);push_field_key(L,k);R("setfield",i,0);
}
int lua_geti(lua_State *L,int i,lua_Integer k) {
    return R("geti",i,k);
}
int lua_rawgeti(lua_State *L,int i,lua_Integer k) {
    return R("rawgeti",i,k);
}
void lua_seti(lua_State *L,int i,lua_Integer k) {
    R("seti",i,k);
}
void lua_rawseti(lua_State *L,int i,lua_Integer k) {
    R("rawseti",i,k);
}"""
        if client.count(client_index) != 1:
            raise ValueError("review ABI field slot and integer wire key layout")
        close_commands = """                if op == "toclose" {
                    if closing.last().is_some_and(|&last| last >= slot) {
                        return Err("invalid closing order".into());
                    }
                    let mut registered = vec![];
                    self.register_close(&mut registered, "(C temporary)", x)?;
                    if !registered.is_empty() {
                        closing.push(slot)
                    }
                } else {
                    if closing.last() != Some(&slot) {
                        return Err("invalid closing slot".into());
                    }
                    closing.pop();
                    self.host_close_slots(s, vec![slot])?;
                    s.put(a, Nil)?
                }
            }
            "resize" => {
                let size = count(if a < 0 { s.top() + 1 + a } else { a })?;
                if closing.last().is_some_and(|&last| last > size) {
                    let start = closing.partition_point(|&slot| slot <= size);
                    self.host_close_slots(s, closing.split_off(start))?;
                }
                s.values.resize(size, Nil)
            }"""
        close_vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        if (host.count(close_commands) != 1
                or close_vm.count("while let Some(target) = remaining.next_back() {") != 1
                or close_vm.count("let value = target.current();") != 1
                or close_vm.count("fn current(self) -> Value {\n        self.borrow().clone()") != 1
                or close_vm.count("C::detach(remaining.as_mut_slice());") != 1):
            raise ValueError("review C close order and current shared target")
        sync_call = """        let mut n = 0;
        let handler = s.pop()?;
        let index = s
            .values
            .len()
            .checked_sub(count(a)? + 1)
            .ok_or("missing function")?;
        let mut args = s.values.split_off(index);
        let handler_index = if data.is_empty() || s.status == "HOOK" {
            None
        } else {
            let ordinal = i64::from_le_bytes(data.try_into().map_err(|_| "invalid handler index")?);
            usize::try_from(ordinal)
                .ok()
                .and_then(|ordinal| ordinal.checked_sub(1))
                .filter(|&slot| slot < index)
        };
        let f = if handler == Nil {
            "pcall"
        } else {
            args.insert(1, handler);
            "xpcall"
        };
        let outer = std::mem::take(&mut self.handler_exhausted);
        #[cfg(target_os = "linux")]
        let bridge = op == "call"
            && f == "pcall"
            && self.debug_state.require_base.is_some()
            && self.debug_state.retry_depth == Some(self.native_depth)
            && self.debug_state.failed.as_ref().is_some_and(Vec::is_empty)
            && self.threads.peer_failure.as_ref().is_some_and(|frame| {
                frame.id == self.threads.current
                    && frame.unprotected == self.debug_state.stack.len()
                    && frame.deferred.is_empty()
            })
            && matches!(args.first(), Some(Function(id)) if self.byte_functions.contains_key(id)
                || self.functions.get(*id).is_some_and(Option::is_some));
        #[cfg(not(target_os = "linux"))]
        let bridge = false;
        // The prefix is the caller's only visible part of this request.
        // Select the handler by its absolute slot, even if two slots
        // initially hold the same function.
        let call = |vm: &mut Self, slots: Option<&super::locals::Bindings>| {
            if bridge {
                return vm.native_protected("call", args, None, None);
            }
            let slot = handler_index.and_then(|i| slots?.get(i).map(|(_, slot)| slot.clone()));
            if slot.is_some() {
                vm.native_protected(f, args, None, slot)
            } else {
                vm.native(f, args)
            }
        };
        let result = if s.values.is_empty() {
            // All request operands have moved into the protected call.
            self.roots.clear_host_stack(s);
            call(self, None)
        } else {
            self.with_host_slot_view(s, call)
        };
        let exhausted = std::mem::replace(&mut self.handler_exhausted, outer);
        let mut r = result?.into_iter();
        if r.next() == Some(Bool(true)) {
            if b == -1 {
                s.values.extend(r)
            } else {
                let len = count(b)?;
                s.values.extend(r.take(len));
                s.values.resize(index + len, Nil)
            }
        } else {
            let error = r.next().unwrap_or(Nil);
            n = self.host_error_status(&error, f == "xpcall" && exhausted);
            s.values.push(error)
        }
        Ok((n, vec![]))
    }"""
        call_vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        sync_call_client = """    int64_t errslot=err ? lua_absindex(L,err) : 0;
    if(err) lua_pushvalue(L,err); else lua_pushnil(L);
    if (!k || !L->handler || !lua_isyieldable(L)) {
        const char *command=op[0]=='c' ? "call" : "pcall";
        if (!errslot) return R(command,nargs,results);
        return request(L,command,nargs,results,(const char *)&errslot,sizeof(errslot));
    }"""
        if (host.count(sync_call) != 1 or client.count(sync_call_client) != 1
                or call_vm.count("if let Some(slot) = handler_slot {\n                active.slot = Some(slot);") != 1
                or call_vm.count('if name == "xpcall" && caller.is_some() {\n            self.debug_state.retain_native(args.iter().take(2).cloned());') != 1
                or call_vm.count("let mut active = self.active_handler(function, caller.is_some());") != 1
                or call_vm.count("let success = if caller.is_some() && !self.debug_state.hook_enabled {\n                    self.debug_state.pop_success(name)") != 1):
            raise ValueError("review synchronous C prefix and Lua protected call slots")
        invoke = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        direct_retain = """        let mark = self.roots.mark();
        self.roots.value(&f);
        // A direct C callback takes ownership of its arguments once its
        // editable API stack is installed. Keep the function itself live.
        #[cfg(feature = "c-host")]
        let callback = {
            let peer = |id| matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h >= 0);
            match &f {
                Value::Function(id) if peer(id) => Some(self.roots.mark()),
                Value::Native(_) | Value::Function(_) => None,
                // A callable receiver becomes argument one. The resolved
                // callback occupies the function slot.
                _ if self.peer.is_some()
                    && matches!(self.check_call_chain(&f), Ok(Value::Function(id)) if peer(&id)) =>
                {
                    Some(mark)
                }
                _ => None,
            }
        };
        self.roots.values(&args);
        let retained = self.roots.mark();
        #[cfg(feature = "c-host")]
        let retained = callback.unwrap_or(retained);
        // An editable caller row owns its live operands separately.
        let retained = if transfer { mark } else { retained };"""
        direct_setup = """        s.values = args;
        s.registry = Table(self.registry);
        s.upvalues = self.callback_slots[&id].clone();
        let [levels, peak] = self.host_call_levels();
        let mut entry = [0; 24];
        for (field, value) in
            entry
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip([self.threads.current, levels, peak])
        {
            field.copy_from_slice(&(value as i64).to_le_bytes());
        }
        send(Reply::Call, handle, &entry)?;"""
        direct_handoff = """        // Each request now traces the current row, including any edits.
        self.roots.restore(caller);
        self.roots.value(&Function(id));
        let result = self.host_callback_session(&mut s, vec![]);"""
        request_root = """            let mark = self.roots.mark();
            // Hold the request target across reentrant calls and GC.
            // Between calls the client must root the thread in Lua.
            self.roots.value(&Thread(id));
            let caller = self.threads.current;
            let current = id == caller;
            if current {
                self.roots.host_stack(s);
            } else {
                // The parked thread traces its own editable row below.
                // A snapshot would retain values replaced by reentry.
                self.roots.value(&Thread(caller));
                self.roots.clear_host_stack(s);
            }
            for cell in &s.upvalues {
                self.roots.slot(cell)
            }"""
        direct_entry = """    pub(super) fn host_callback(
        &mut self,
        handle: i64,
        id: usize,
        args: Values,
        caller: super::gc::Mark,
    ) -> Result<Values> {
        if handle < 0 {"""
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        if (threads.count("if let Some(values) = self.test_slots.get(&id) {\n            values.iter().for_each(&mut visit);") != 1
                or gc.count(".trace(id, |v| queue.extend(Object::from_value(v)));") != 1):
            raise ValueError("review parked caller row collection roots")
        resolve_receiver = """                    let target = self.call_redirect(&f, &mut redirects)?;
                    args.insert(0, f);
                    f = target;"""
        if (invoke.count(direct_retain) != 1
                or host.count(direct_setup) != 1
                or host.count(direct_handoff) != 1
                or host.count(request_root) != 1
                or host.index(direct_setup) >= host.index(direct_handoff)
                or invoke.count(resolve_receiver) != 1
                or host.count(direct_entry) != 1
                or host.index(direct_entry) >= host.index(direct_setup)):
            raise ValueError("review direct callback request root handoff")
        tree = """            Expr::Concat(parts) => {
                // Evaluate left to right before invoking any __concat
                // handlers, then combine the values right to left.
                let base = self.roots.mark();
                let mut values = Vec::with_capacity(parts.len());
                for part in parts {
                    let value = self.scalar_argument(env, part, None, &mut values, base)?;
                    values.push(value);
                }
                while values.len() > 1 {
                    if let Some((start, value)) =
                        self.concat_run(0, values.len(), |i| Ok(values[i].clone()))?
                    {
                        values.truncate(start);
                        values.push(value);
                    } else {
                        let right = values.pop().ok_or("empty concat")?;
                        let left = values.pop().ok_or("empty concat")?;
                        let operation = self.prepare_binary("..", left, right)?;
                        let result = if let meta::Operation::Call(_, args, _) = &operation {
                            let earlier = values.len();
                            values.extend_from_slice(args);
                            let result =
                                self.source_metamethod(env, "..", operation, &mut values, base)?;
                            values.truncate(earlier);
                            result
                        } else {
                            operation.finish(self)?
                        };
                        values.push(result);
                    }
                }
                values.pop().ok_or("empty concat")?
            }
            Expr::Binary(op, a, b, lines) => {
                if let Some((op, _)) = lines {
                    self.expression_hook(*op)?;
                }
                match *op {
                    "and" | "or" => {
                        let left = self.one(env, a)?;
                        if truth(&left) == (*op == "or") {
                            left
                        } else {
                            self.one(env, b)?
                        }
                    }
                    _ => {
                        // CONCAT first copies both operands into adjacent slots.
                        // Arithmetic and comparisons can read a local in place.
                        let base = self.roots.mark();
                        let mut left = if *op == ".."
                            || matches!(
                                b.as_ref(),
                                Expr::Nil
                                    | Expr::Bool(_)
                                    | Expr::Int(_)
                                    | Expr::Float(_)
                                    | Expr::Bytes(_)
                            ) && !self.debug_state.hook_enabled
                        {
                            Operand::Saved(self.one(env, a)?)
                        } else {
                            self.operand(env, a, false)?
                        };
                        if let Some((_, end)) = lines {
                            if *op == ".."
                                && self.debug_state.hook_enabled
                                && let Operand::Saved(value) = &mut left
                            {
                                self.operand_line(*end, Some(value), &mut [], base)?;
                            } else {
                                self.expression_hook(*end)?;
                            }
                        }
                        // CONCAT always copies its left operand. Arithmetic
                        // temporaries also precede the right-hand call.
                        let (mut left, mut right) = if matches!(left, Operand::Saved(_))
                            && Self::argument_call(b)
                            && (*op == ".."
                                || matches!(
                                    a.as_ref(),
                                    Expr::Binary(..)
                                        | Expr::Unary(..)
                                        | Expr::Call(..)
                                        | Expr::Method(..)
                                        | Expr::Index(..)
                                        | Expr::Paren(..)
                                )) {
                            let mut first = [left.read(self, env)];
                            let right = self.scalar_argument(env, b, None, &mut first, base)?;
                            let [value] = first;
                            (Operand::Saved(value), right)
                        } else {
                            (left, self.one(env, b)?)
                        };
                        if let Some((line, _)) = lines {
                            if *op == ".."
                                && self.debug_state.hook_enabled
                                && let Operand::Saved(value) = &mut left
                            {
                                self.operand_line(
                                    *line,
                                    Some(value),
                                    std::slice::from_mut(&mut right),
                                    base,
                                )?;
                            } else {
                                self.expression_hook(*line)?;
                            }
                        }
                        let left = left.read(self, env);
                        let operand = match &left {
                            Value::Int(_) => b,
                            Value::Float(x)
                                if matches!(*op, "&" | "|" | "~" | "<<" | ">>")
                                    && matches!(right, Value::Int(_) | Value::Float(_))
                                    && crate::stdlib::exact_int(*x).is_none() =>
                            {
                                a
                            }
                            Value::Float(_) => b,
                            Value::Bytes(_) if *op == ".." => b,
                            _ => a,
                        };
                        let operation = self.prepare_binary(op, left, right).map_err(|err| {
                            self.context_at(err, env, operand, lines.map(|pair| pair.0))
                        })?;
                        let mut result = if let meta::Operation::Call(_, args, _) = &operation {
                            let mut slots = Vec::with_capacity(2);
                            let reverse = matches!(*op, ">" | ">=");
                            if *op == ".." || Self::source_temporary(env, a) {
                                slots.push(at(args, usize::from(reverse)));
                            }
                            if *op == ".." || Self::source_temporary(env, b) {
                                slots.push(at(args, usize::from(!reverse)));
                            }
                            self.source_metamethod(env, op, operation, &mut slots, base)?
                        } else {
                            self.finish_binary(op, operation)?
                        };
                        if let Some((_, end)) = lines {
                            if *op == ".." && self.debug_state.hook_enabled {
                                self.operand_line(*end, Some(&mut result), &mut [], base)?;
                            } else {
                                self.roots.value(&result);
                                self.expression_hook(*end)?;
                            }
                        }
                        result
                    }
                }
            }"""
        if meta.count(scan) != 1 or rust.count(registers) != 1 or vm.count(tree) != 1:
            raise ValueError("review grouped concatenation selection, publication and continuation")
    if name == "step_quota":
        gc_step = """    fn gc_step(&mut self, size: i64) -> bool {
        #[cfg(feature = "c-host")]
        {
            self.collector.after_atomic = None;
            self.collector.cycle = HostCycle::default();
        }
        if self.collector.mode == Mode::Incremental
            && (self.collector.stepsize == 0 || self.collector.stepmul == 0)
        {
            self.collect_live();
            return true;
        }
        self.collector.debt = 0;
        if self.collector.work.is_empty() {
            self.mark_live(false);
        }
        let work = step_quota(size, self.collector.stepsize, self.collector.stepmul);
        self.sweep(work);
        self.collector.work.is_empty()
    }"""
        if rust.count(gc_step) != 1:
            raise ValueError("review ordinary step dispatch and sweep budget")
    if name == "traversal_charge":
        method = """    pub(super) fn traversal_work(&self) -> usize {
        traversal_charge(self.array.capacity(), self.sparse.capacity())
    }"""
        if (rust.count(method) != 1 or rust.count("type Entry = (Key, Value);") != 1
                or rust.count("    array: Vec<Value>,") != 1
                or rust.count("    sparse: Vec<Entry>,") != 1):
            raise ValueError("review table traversal charge and element width assumptions")
    if name == "start_host_cycle":
        dispatch = """                if self.peer.is_some() {
                    // The C entry already supplied its stack. A Lua call to
                    // collectgarbage reaches this point without that entry.
                    self.plan_host_step(args);
                    return Ok(Value::Bool(self.host_gc_step(size)));
                }"""
        api = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        preplan = """            "gc" => {
                let peer = self.peer.as_mut().unwrap();
                let prefix = thread_prefix(&peer.call_bases, self.threads.current);
                let previous = peer.gc_top.replace((prefix + 1 + s.values.len(), true));
                if a == 5 {
                    self.plan_host_step(&s.values);
                }
                let result = if matches!(a, 2 | 5) && !self.finalizing() {
                    self.with_host_caller_slots(s, |vm| vm.host_control(op, a, b, data))
                } else {
                    self.host_control(op, a, b, data)
                };
                self.peer.as_mut().unwrap().gc_top = previous;
                n = result?;
            }"""
        control = (ROOT / "src/host_control.rs").read_text(encoding="utf8")
        actions = """            let actions = [
                "stop",
                "restart",
                "collect",
                "count",
                "count",
                "step","""
        if control.count(actions) != 1 or control.count("if self.finalizing() {\n            return Ok(-1);") != 1:
            raise ValueError("review C collect and step selectors and finalization gate")
        if rust.count(dispatch) != 1 or api.count(preplan) != 1:
            raise ValueError("review Lua and C step entry planning")
    if name == "prototype_charge":
        compiler = (ROOT / "src/compiler.rs").read_text(encoding="utf8")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        for source, step in (
            (compiler, 'let mut parser = Parser::<STREAM> {\n        #[cfg(feature = "c-host")]\n        functions: 1,'),
            (compiler, """    fn function(&mut self, method: bool, first: u32) -> Parsed<Expr> {
        #[cfg(feature = "c-host")]
        {
            self.functions += 1;
        }"""),
            (compiler, 'parser.deep,\n        #[cfg(feature = "c-host")]\n        parser.functions,'),
            (vm, """        if !allow_fixed && self.peer.is_some() {
            self.collector.parser_tables = self.collector.parser_tables.saturating_add(1);
        }
        self.parse_input(args, mode, allow_fixed, slots, None)"""),
            (vm, """            if self.peer.is_some()
                && let Ok((_, _, _, count)) = &parsed
            {
                self.collector.parser_tables = self.collector.parser_tables.saturating_add(*count);
            }"""),
            (rust, "self.collector.parser_tables = 0;"),
        ):
            if source.count(step) != 1:
                raise ValueError("review scanner anchors and parser cache accounting")
        discover = """    fn discover_prototype(&mut self, key: ProtoKey) {
        if let Some((charge, children)) = self.prototypes.get_mut(&key).and_then(|p| p.gray.take())
        {
            self.pending.push(HostGray::Prototype(charge, children));
        }
    }"""
        queue = """fn queue_prototype(function: &super::bytevm::ByteFn, cycle: &mut HostCycle) {
    let mut todo = vec![(&function.proto, &function.origin)];
    while let Some((proto, origin)) = todo.pop() {
        let std::collections::btree_map::Entry::Vacant(entry) =
            cycle.prototypes.entry(Rc::as_ptr(&origin.key))
        else {
            continue;
        };
        let charge = prototype_charge(
            proto.constants.len(),
            proto.upvalues.len(),
            proto.protos.len(),
            proto.debug.locals.len(),
        );
        let children = origin
            .children()
            .iter()
            .map(|child| Rc::as_ptr(&child.key))
            .collect();
        entry.insert(HostPrototype {
            _owner: Rc::downgrade(&origin.key),
            gray: Some((charge, children)),
        });
        let strings = &mut cycle.strings;
        for item in &proto.constants {
            if let crate::chunk::Constant::Bytes(bytes) = item {
                strings.record(super::ByteKey::Shared(bytes.clone()));
            }
        }
        let mut owners = origin.names.iter();
        for name in crate::codegen::Origin::names(proto) {
            if name.len() > crate::chunk::MAX_SHORT_STRING
                && let Some(owner) = owners.next()
            {
                strings.record(super::ByteKey::Shared(owner.clone()));
            } else {
                strings.record(super::ByteKey::Shared(Rc::new(name.clone())));
            }
        }
        todo.extend(proto.protos.iter().zip(origin.children().iter()));
    }
    cycle.discover_prototype(Rc::as_ptr(&function.origin.key));
}"""
        if rust.count(queue) != 1 or rust.count(discover) != 1:
            raise ValueError("review shared prototype discovery, charges and marked names")
        codegen = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
        dump = (ROOT / "src/dump.rs").read_text(encoding="utf8")
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        for source, edge in (
            (codegen, "key: info.statements.clone(),"),
            (codegen, """    pub(crate) fn names(proto: &Proto) -> impl Iterator<Item = &Vec<u8>> {
        proto
            .source
            .iter()
            .chain(proto.debug.upvalue_names.iter().flatten())
            .chain(proto.debug.locals.iter().filter_map(|v| v.name.as_ref()))
    }

    pub(crate) fn decoded(proto: &Proto, owners: &crate::chunk::NameOwners) -> Self {
        Self {
            key: Default::default(),
            names: if owners.is_empty() {
                Vec::new()
            } else {
                Self::names(proto)
                    .filter_map(|name| owners.get(&name.as_ptr()).cloned())
                    .collect()
            },"""),
            (codegen, ".filter(|s| s.len() > crate::chunk::MAX_SHORT_STRING)"),
            (dump, "lowered.into_source(&self.lines, &self.identifiers);"),
            (compiler, """    fn name(&mut self) -> Parsed<String> {
        if !matches!(self.peek(), Token::Name(_)) {
            return Err(self.error("<name> expected"));
        }
        match self.take() {
            Token::Name(s) => {
                if s.len() > crate::chunk::MAX_SHORT_STRING {
                    let owner = self.literals.intern(s.as_bytes().to_vec());
                    Rc::make_mut(self.identifiers.get_or_insert_with(Rc::default)).insert(owner);
                }
                Ok(s)
            }
            _ => unreachable!("name token"),
        }
    }"""),
            (vm, "identifiers: env.captured.as_ref().and_then(|c| c.identifiers.clone()),"),
            (vm, "let (proto, origin) = lowered.into_source(&lines, &identifiers);"),
            (vm, "let function = bytevm::ByteFn::with_origin(proto, env, origin);"),
            (codegen, """    fn bind_identifiers(&mut self, proto: &mut Proto, ids: &HashSet<std::rc::Rc<Vec<u8>>>) {
        for item in &mut proto.constants {
            if let Constant::Bytes(bytes) = item
                && bytes.len() > MAX_SHORT_STRING
                && let Some(owner) = ids.get(bytes.as_ref())
            {
                *bytes = owner.clone();
            }
        }
        for name in Self::names(proto).skip(usize::from(proto.source.is_some())) {
            if name.len() > MAX_SHORT_STRING {
                self.names.push(
                    ids.get(name)
                        .cloned()
                        .unwrap_or_else(|| std::rc::Rc::new(name.clone())),
                );
            }
        }
        if let Some(children) = &mut self.children {
            for (child, body) in std::rc::Rc::make_mut(children)
                .iter_mut()
                .zip(&mut proto.protos)
            {
                child.bind_identifiers(body, ids);
            }
        }
    }"""),
            ((ROOT / "src/chunk.rs").read_text(), """    fn string(&mut self) -> WireResult<Option<Vec<u8>>> {
        let track = self.owners.is_some();
        let Some(entry) = self.wire_string()? else {
            return Ok(None);
        };
        let bytes = entry.raw.to_vec();
        if track && bytes.len() > MAX_SHORT_STRING {
            let owner = entry
                .shared
                .get_or_insert_with(|| Rc::new(bytes.clone()))
                .clone();
            if let Some(owners) = &mut self.owners {
                owners.insert(bytes.as_ptr(), owner);
            }
        }
        Ok(Some(bytes))
    }"""),
            (codegen, "Origin::source(info, lowered.children)"),
            (codegen, "children: Self::share(children),"),
            (codegen, "(!children.is_empty()).then(|| std::rc::Rc::new(children))"),
            (codegen, "self.children.as_deref().map_or(&[], Vec::as_slice)"),
            (codegen, ".map(|child| Self::decoded(child, owners))"),
            (codegen, "self.proto.protos.push(lowered.proto);"),
            (codegen, "let mut origin = Origin::source(info, self.children);"),
            (codegen, "origin.bind_identifiers(&mut self.proto, &ids.names);"),
            (bytevm, "let origin = crate::codegen::Origin::decoded(&proto, names);"),
            (bytevm, "origin: f.origin.children()[ins.bx()].clone(),"),
        ):
            if source.count(edge) != 1:
                raise ValueError("review lexical and decoded prototype identities")
    if name == "sparse_border":
        def prefix_model(unit, name):
            text = (ROOT / f"verification/{unit}.rs").read_text()
            start = text.index(f"    spec fn {name}(")
            return text[start:text.index("\n    }", start) + 6]

        for spec in ("prefix_occupied", "probe_gap", "probe_border"):
            if prefix_model("border", spec) != prefix_model("deferred", spec):
                raise ValueError(f"table trace and search disagree on {spec}")
        # Remove exactly the two checked annotations, including the
        # cardinality descent. Do not rewrite either membership query.
        for annotation in ("""            invariant
                1 <= hi <= table.live + 1,
                table.live < i64::MAX,
                table.live + 1 < table.keys.len(),
                prefix_occupied(table.keys@, hi as int) < hi,
                probe_gap(table.keys@, hi as int) == probe_gap(table.keys@, table.live + 1),
                lo == 0,
            decreases hi,
        {
            proof {
                assert(prefix_occupied(table.keys@, hi as int)
                    == prefix_occupied(table.keys@, hi - 1) + 1);
                assert(hi > 1);
            }""", """            invariant
                0 <= lo < hi <= table.live + 1,
                table.live < i64::MAX,
                table.live + 1 < table.keys.len(),
                lo == 0 || table.keys@[lo as int],
                !table.keys@[hi as int],
                probe_border(table.keys@, lo as int, hi as int)
                    == probe_border(table.keys@, 0, probe_gap(table.keys@, table.live + 1)),
            decreases hi - lo,
        {"""):
            if verus.count(annotation) != 1:
                raise ValueError("review sparse table invariants")
            verus = verus.replace("\n" + annotation, " {")
        dispatch = """    fn len(&self, id: usize) -> i64 {
        let table: &Table = &self.tables[id];
        if let Some(n) = table.contiguous_len() {
            table.remember_length(n);
            return n;
        }
        let n = table.array_border();
        table.remember_length(n);
        let n = table.extend_border(n);
        if n >= 0
            && (n == 0 || table.contains_key(&Key::Int(n)))
            && (n == i64::MAX || !table.contains_key(&Key::Int(n + 1)))
        {
            return n;
        }
        sparse_border(table)
    }"""
        storage = (ROOT / "src/storage.rs").read_text()
        remember = """    pub(super) fn remember_length(&self, n: i64) {
        self.length_hint.set(n as u32);
    }"""
        if rust.count(dispatch) != 1 or storage.count(remember) != 1:
            raise ValueError("review table length fast path and border call")
    if name == "advance_work":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        recent = """    fn allocate_guest_slot(&mut self) -> Result<usize> {
        if self.free_tables.is_empty() {
            self.tables
                .try_reserve(1)
                .map_err(|_| "not enough memory")?;
        }
        if let Some(count) = &mut self.table_budget {
            *count = count
                .checked_sub(1)
                .ok_or("table allocation budget exceeded")?;
        }
        self.collector.charge(64);
        let id = self.alloc();
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            self.collector.recent_slots.push(id);
        }
        Ok(id)
    }"""
        if vm.count(recent) != 1:
            raise ValueError("review successful host allocation logging before atomic")
        locals_source = (ROOT / "src/locals.rs").read_text(encoding="utf8")
        host_slots = """    pub(super) fn visit_host_slots(&self, function: &Value, mut visit: impl FnMut(&Value)) {
        // Hidden varargs leave the original function and cleared fixed
        // arguments below the extras, then copy the function and params.
        if let Some(fixed) = self.hidden_fixed {
            if let Some(slots) = &self.original {
                slots[1..].iter().for_each(&mut visit);
            } else {
                for _ in 0..fixed {
                    visit(&Value::Nil);
                }
            }
            if let Some(extra) = &self.extra
                && let Ok(values) = extra.try_borrow()
            {
                values.iter().for_each(&mut visit);
            }
            visit(function);
        }
        if let Some(view) = &self.view {
            for slot in view.regs.iter().take(view.limit) {
                if let Ok(value) = slot.try_borrow() {
                    visit(&value);
                }
            }
        } else {
            for (_, slot) in self.bindings.iter() {
                if let Ok(value) = slot.try_borrow() {
                    visit(&value);
                }
            }
        }
    }"""
        debug_groups = """    pub(super) fn trace_protected(&self, mut visit: impl FnMut(&Value)) {
        // Between the call hook and parameter binding the handoff owns
        // this value. Afterwards only the live slot should keep it alive.
        if let Some((_, value)) = &self.hook_vararg {
            visit(value);
        }
        for (_, value) in &self.operands {
            visit(value);
        }
        for (function, frame) in self.stack.iter().zip(&self.locals) {
            frame.trace_original(&mut visit);
            if matches!(function, Value::Native("pcall" | "xpcall")) {
                for (_, slot) in frame.bindings.iter() {
                    visit(&slot.borrow());
                }
            }
        }
    }"""
        debugger = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        if debugger.count(debug_groups) != 1:
            raise ValueError("review debugger roots and protected call snapshots")
        source_hidden = """        self.hidden_fixed = match env.varargs {
            Varargs::Hidden(_) => {
                u8::try_from(env.captured.as_ref().map_or(0, |f| f.params.len())).ok()
            }
            _ => None,
        };
        self.extra = match &env.varargs {
            Varargs::Hidden(args) => args.clone(),
            _ => None,
        };"""
        register_hidden = """        self.hidden_fixed = (function.proto.flags & 1 != 0).then_some(function.proto.num_params);
        self.extra = extra.filter(|_| function.proto.flags & 1 != 0).cloned();"""
        if any(locals_source.count(part) != 1 for part in (host_slots, source_hidden, register_hidden)):
            raise ValueError("review active register limits and readable lexical bindings")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        saved_values = """    #[cfg(feature = "c-host")]
    pub(super) fn visit_peer_values(&self, mut visit: impl FnMut(&Value)) -> usize {
        if let Some(prefix) = &self.prefix {
            for (_, cell) in prefix.cells.iter() {
                visit(&cell.borrow());
            }
            prefix.cells.len()
        } else {
            self.slots.values.iter().for_each(visit);
            self.slots.values.len()
        }
    }"""
        api = (ROOT / "src/test_api.rs").read_text(encoding="utf8")
        park_prefix = """    pub(super) fn peer_call(
        lua: &mut Lua,
        mut slots: ApiStack,
        prefix: Option<(usize, super::locals::Bindings)>,
        closing: Vec<usize>,
        handle: i64,
        count: i64,
        protected: bool,
    ) -> Self {
        let prefix = prefix.and_then(|(index, cells)| {
            let frame = lua.debug_state.locals.get_mut(index)?;
            let previous = std::mem::replace(&mut frame.bindings, cells.clone());
            // The cells own the values while parked. Retain only the
            // slot positions needed to rebuild the continuation stack.
            slots.values.fill(Nil);
            Some(ParkedPeerPrefix {
                index,
                cells,
                previous,
            })
        });
        Self {
            direct: false,
            protected,
            count,
            prefix,
            ..Self::peer(slots, closing, Some(handle))
        }
    }"""
        activate_prefix = """    pub(super) fn activate(&self, roots: &mut super::gc::Roots) {
        #[cfg(feature = "c-host")]
        if let Some(prefix) = &self.prefix {
            for (_, cell) in prefix.cells.iter() {
                roots.slot(cell);
            }
        } else if self.peer.is_some() {
            roots.host_stack(&self.slots);
        } else {
            roots.values(&self.slots.values);
        }
        #[cfg(not(feature = "c-host"))]
        roots.values(&self.slots.values);
        self.trace_contents(|value| roots.value(value));
    }

    // A resumed C continuation now owns both rows on its editable API
    // stack. The suspended row must stop rooting the old values.
    pub(super) fn prepare_resume(&self, roots: &mut super::gc::Roots, values: &[Value]) {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            roots.clear_host_stack(&self.slots);
            return;
        }
        roots.values(values);
    }"""
        restore_prefix = """    fn into_active(self, _lua: &mut Lua) -> Self {
        #[cfg(feature = "c-host")]
        if _lua.peer.is_some() {
            let mut frame = self;
            if let Some(prefix) = frame.prefix.take() {
                for (value, (_, cell)) in frame.slots.values.iter_mut().zip(prefix.cells.iter()) {
                    *value = std::mem::replace(&mut *cell.borrow_mut(), Nil);
                }
                if let Some(results) = &mut frame.returning {
                    let start = frame.slots.values.len() - results.len();
                    results.clone_from_slice(&frame.slots.values[start..]);
                }
                if let Some(debug) = _lua.debug_state.locals.get_mut(prefix.index)
                    && Rc::ptr_eq(&debug.bindings, &prefix.cells)
                {
                    debug.bindings = prefix.previous;
                }
            }
            for (index, value) in &mut frame.close {
                *value = frame.slots.get(*index);
            }
            return frame;
        }
        self
    }

    pub(super) fn close(self, lua: &mut Lua, result: Result<()>) -> Result<()> {
        self.into_active(lua)
            .finish(lua, result.map(|()| vec![]))
            .map(|_| ())
    }"""
        shared_debug_row = """                if frame.shares_peer_prefix() {
                    // The debug frame owns the same cells during
                    // suspension and active execution of the callee.
                    None
                } else {
                    Some(frame.peer_values())
                }"""
        held_return = """        if let Some(returning) = self.returning.take() {
            // A closer's own return list is discarded, even after a yield.
            return lua.finish_api(&mut self.slots, self.close, Ok(returning));
        }"""
        bare_resume_return = """        if target == ResumeTarget::Return {
            // A bare lua_yield returns the next resume arguments. They
            // follow the saved prefix while implicit closers inspect it.
            #[cfg(feature = "c-host")]
            if self.held && !self.close.is_empty() {
                self.slots.values.extend_from_slice(&values);
            }
            return lua.finish_api(&mut self.slots, self.close, Ok(values));
        }"""
        pending_return = """                let next = ApiContinuation {
                    resume_with: ApiContinuation::resume_inner,
                    #[cfg(feature = "c-host")]
                    peer: None,
                    #[cfg(feature = "c-host")]
                    held: false,
                    #[cfg(feature = "c-host")]
                    prefix: None,
                    slots,
                    close,
                    returning: Some(result?),
                    context: None,
                    protected: false,
                    count: 0,
                    suspended: false,
                    direct: false,
                };"""
        resume_transfer = """        // Keep the prefix with the thread across yields and collections.
        // A self-close can discard it before returning to this request.
        match self.threads.peer_prefix.entry(id) {
            std::collections::hash_map::Entry::Occupied(_) => {
                self.threads.swap_peer_slots(id, slots);
                slots.clear();
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                if !slots.is_empty() {
                    entry.insert(std::mem::take(slots));
                }
            }
        }
        // A self-close can consume the base markers before resume returns.
        let parked = !closing.is_empty();
        if parked {
            self.peer
                .as_mut()
                .unwrap()
                .closing
                .insert(id, std::mem::take(closing));
        }
        // The thread now owns the prefix and the continuing frame.
        // Keeping the exposed row would pin replaced continuation slots.
        self.roots.clear_host_stack(stack);
        let outcome = self.resume_target(id, args, main);
        let slots = &mut stack.values;"""
        resumed_host_row = """        s.values.extend(args);
        send(
            dispatch,
            handle,
            &(self.threads.current as i64).to_le_bytes(),
        )?;
        self.host_callback_session(s, closing)
    }"""
        guard_vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        resume_guard = """    fn guarded_to<T>(&mut self, limit: usize, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= limit {
            return Err("C stack overflow".into());
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }"""
        if (any(api.count(piece) != 1 for piece in (saved_values, park_prefix, activate_prefix, restore_prefix))
                or coroutine.count(shared_debug_row) != 1 or api.count(held_return) != 1
                or coroutine.count("Api(Box<super::test_api::ApiContinuation>),") != 1
                or coroutine.count(resume_transfer) != 1
                or guard_vm.count(resume_guard) != 1
                or (ROOT / "src/host_api.rs").read_text(encoding="utf8").count(resumed_host_row) != 1
                or api.count(bare_resume_return) != 1 or api.count(pending_return) != 1):
            raise ValueError("review suspended C caller stack projection")
        parent_depth = """        let original = self.debug_state.stack.len();
        let handler = match handler_slot {
            Some(cell) => Some(ProtectedHandler::Slot(cell)),
            None => handler.map(ProtectedHandler::Value),
        };
        let mut frames = vec![Activation::Protected(handler, Some(original))];
        let depth = self.threads.yield_depth.replace(self.depth + 1);
        let result = self.run_protected_stack(&mut frames, ByteExit::TailCall(target, args));
        self.threads.yield_depth = depth;
        match result {
            Ok(Stop::Yield(values)) => {
                // The temporary boundary only services the original
                // synchronous request. After a yield, only pcallk catches.
                if !protected {
                    frames[0] = Activation::Call(original);
                }
                self.threads.peer_callee = frames;
                Ok((true, values))
            }"""
        parent_append = """        continuation.activate(&mut self.roots);
        stack.push(Activation::Api(continuation));
        #[cfg(feature = "c-host")]
        if !self.threads.peer_callee.is_empty() {
            let mut callee = std::mem::take(&mut self.threads.peer_callee);
            self.activate_stack(&mut callee);
            stack.append(&mut callee);
        }"""
        parent_slots = """        let args = s.values.split_off(base + 1);
        let target = s.pop()?;
        let handler = (handler != Nil).then_some(handler);
        let previous = std::mem::take(&mut self.handler_exhausted);
        let call = |vm: &mut Self, slots: Option<&super::locals::Bindings>| {
            let prefix = slots.map(|slots| (vm.debug_state.locals.len() - 1, slots.clone()));
            let handler_slot = count(errslot)
                .ok()
                .and_then(|ordinal| ordinal.checked_sub(1))
                .and_then(|index| slots?.get(index))
                .map(|(_, cell)| cell.clone());
            let result = vm.host_nested_call(target, args, handler, handler_slot, protected)?;
            Ok((result, prefix))
        };
        let result = if s.values.is_empty() {
            // All request operands have moved into the protected call.
            self.roots.clear_host_stack(s);
            call(self, None)
        } else {
            self.with_host_slot_view(s, call)
        };
        let exhausted = std::mem::replace(&mut self.handler_exhausted, previous);
        let ((paused, mut values), prefix) = result?;
        if paused {
            let slots = std::mem::replace(s, ApiStack::new(&[], vec![])?);
            let frame = super::test_api::ApiContinuation::peer_call(
                self,
                slots,
                prefix,
                std::mem::take(closing),
                handle,
                results,
                protected,
            );
            self.threads.api_request = Some((None, Box::new(frame)));
            self.debug_state.native_yield = true;
            return Ok((1, values));
        }"""
        host_calls = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        if (coroutine.count(parent_depth) != 1 or coroutine.count(parent_append) != 1
                or host_calls.count(parent_slots) != 1):
            raise ValueError("review parked C slots, protection depth and nested callee order")
        thread_row = """    pub(super) fn host_step_row(
        &self,
        id: usize,
        mut visit: impl FnMut(&Value),
    ) -> (usize, usize, usize) {
        let prefix = self.host_prefix(id);
        prefix.iter().for_each(&mut visit);
        let mut active = 0;
        match self.states.get(&id) {
            Some(State::New(value)) if !matches!(value, Value::Nil) => {
                visit(value);
                active = 1;
            }
            Some(State::Suspended(stack)) if self.visible_yield_slots(id) => {
                if let Some(debug) = self.debug.get(&id) {
                    // Each nested host call parks its caller immediately
                    // before a call boundary tagged by debug depth.
                    let mut parents = stack
                        .windows(2)
                        .filter_map(|pair| match pair {
                            [
                                Activation::Api(frame),
                                Activation::Protected(_, Some(depth)) | Activation::Call(depth),
                            ] => Some((*depth, frame)),
                            _ => None,
                        })
                        .peekable();
                    for (i, function) in debug.stack.iter().enumerate() {
                        active += 1;
                        // Only the innermost callback exposes its slots
                        // in the editable API row below.
                        if i + 1 == debug.stack.len() {
                            visit(function);
                            break;
                        }
                        if let Some((_, frame)) = parents.next_if(|(depth, _)| *depth == i + 1) {
                            visit(function);
                            active += frame.visit_peer_values(&mut visit);
                        } else if let Some(frame) = debug.locals.get(i) {
                            visit(frame.original_function(function));
                            frame.visit_host_slots(function, |value| {
                                visit(value);
                                active += 1;
                            });
                        } else {
                            visit(function);
                        }
                    }
                }
            }
            _ => {}
        }
        let row = self.test_slots.get(&id).map_or(&[][..], Vec::as_slice);
        row.iter().for_each(visit);
        (prefix.len(), active, row.len())
    }"""
        resume_row = """    pub(super) fn host_prefix(&self, id: usize) -> &[Value] {
        self.peer_prefix.get(&id).map_or(&[], Vec::as_slice)
    }"""
        yield_slots = """    // coroutine.yield exposes its results without an API continuation.
    // They can be read or replaced through the debugger, but they own
    // no saved callback close markers.
    #[cfg(feature = "c-host")]
    pub(super) fn visible_yield_slots(&self, id: usize) -> bool {
        self.visible_callback(id)
            || (matches!(self.states.get(&id), Some(State::Suspended(_)))
                && self.peer_prefix.contains_key(&id)
                && matches!(
                    self.debug.get(&id).and_then(|debug| debug.stack.last()),
                    Some(Value::Native("coroutine.yield"))
                ))
    }"""
        if coroutine.count(yield_slots) != 1:
            raise ValueError("review native yield slot visibility")
        visible_row = """    pub(super) fn visible_callback(&self, id: usize) -> bool {
        let stack = match self.states.get(&id) {
            Some(State::Suspended(stack)) if self.peer_prefix.contains_key(&id) => stack,
            Some(State::Failed(stack, ..)) => stack,
            _ => return false,
        };
        matches!(stack.last(), Some(Activation::Api(frame)) if frame.direct)
    }"""
        if any(coroutine.count(part) != 1 for part in (thread_row, resume_row, visible_row)):
            raise ValueError("review dormant body and API row propagation")
        sweep_keys = r"""struct HostStrings {
    content: BTreeSet<super::ByteKey>,
    objects: BTreeMap<*const Vec<u8>, std::rc::Weak<Vec<u8>>>,
}

fn fixed_host_string(bytes: &[u8]) -> bool {
    static FIXED: std::sync::OnceLock<BTreeSet<&'static [u8]>> = std::sync::OnceLock::new();
    if bytes.len() > 40 {
        return false;
    }
    FIXED
        .get_or_init(|| {
            let mut names = BTreeSet::from([b"not enough memory".as_slice()]);
            for line in include_str!("../c-host/fixed.inc").lines() {
                let name = line
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix("\","))
                    .expect("fixed string literal");
                names.insert(name.as_bytes());
            }
            names
        })
        .contains(bytes)
}

#[cfg(feature = "c-host")]
impl HostStrings {
    fn record(&mut self, key: super::ByteKey) {
        // The host's initial strings live on Lua's fixed list. They
        // never consume an ordinary sweep slot, even as table keys.
        if fixed_host_string(key.as_slice()) {
            return;
        }
        if let super::ByteKey::Shared(bytes) = &key
            && bytes.len() > 40
        {
            self.objects
                .entry(Rc::as_ptr(bytes))
                .or_insert_with(|| Rc::downgrade(bytes));
        } else {
            self.content.insert(key);
        }
    }

    fn count(&self) -> usize {
        self.content.len().saturating_add(self.objects.len())
    }
}"""
        if rust.count(sweep_keys) != 1 or rust.count("    strings: HostStrings,") != 1:
            raise ValueError("review sweep content and owner identity counts")
        propagation = """    pub(super) fn plan_host_step(&mut self, stack: &[Value]) {
        if !start_host_cycle(
            self.collector.mode == Mode::Incremental,
            self.collector.after_atomic.is_some(),
            !self.collector.work.is_empty(),
            !self.collector.cycle.costs.is_empty(),
        ) {
            return;
        }
        let cycle = &mut self.collector.cycle;
        // Lua restarts with the main thread and registry both gray.
        // Primitive metatables are then pushed in Lua tag order.
        // Light userdata is stored last in our primitive array.
        cycle.costs.push(1);
        cycle.visited.insert(Object::Table(self.registry));
        cycle
            .pending
            .push(HostGray::Arena(Object::Table(self.registry)));
        for tag in [0, 1, 6, 2, 3, 4, 5] {
            if let Some(id) = self.primitive_metatables[tag]
                && cycle.visited.insert(Object::Table(id))
            {
                cycle.pending.push(HostGray::Arena(Object::Table(id)));
            }
        }
        let remember = |cycle: &mut HostCycle, value: &Value| {
            if let Some(root) = Object::from_value(value) {
                cycle.stack_objects.push(root);
            } else if let Value::Bytes(bytes) = value {
                cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
            }
        };
        // Direct C calls and the debug stack share function positions.
        // Preserve all remaining caller slots below the projected roots.
        let prefix = self.peer.as_ref().map_or(0, |peer| {
            peer.gc_prefix(self.threads.current, self.debug_state.stack.len())
        });
        let resume = self.threads.host_prefix(self.threads.current);
        for value in resume {
            remember(cycle, value);
        }
        let mut callers = self
            .peer
            .iter()
            .flat_map(|peer| &peer.call_roots)
            .filter(|root| root.0 == self.threads.current)
            .peekable();
        let mut active = 0usize;
        for (i, function) in self.debug_state.stack.iter().enumerate() {
            while callers.peek().is_some_and(|root| root.1 <= i) {
                remember(cycle, &callers.next().unwrap().2);
            }
            let frame = self.debug_state.locals.get(i);
            remember(
                cycle,
                frame.map_or(function, |f| f.original_function(function)),
            );
            active += 1;
            if let Some(frame) = frame {
                frame.visit_host_slots(function, |value| {
                    remember(cycle, value);
                    active += 1;
                });
            }
            for (depth, value) in &self.debug_state.operands {
                if *depth == i + 1 {
                    remember(cycle, value);
                    active += 1;
                }
            }
        }
        for (_, _, value) in callers {
            remember(cycle, value);
        }
        for value in stack {
            remember(cycle, value);
        }
        let charge = host_thread_charge(prefix, resume.len(), active, stack.len());
        if self.threads.current == 0 {
            cycle.thread_work = Some(charge);
        } else {
            // The main stack is parked while the child is running. The
            // active stack becomes gray only when its thread is reached.
            cycle.running = Some((
                self.threads.current,
                charge,
                std::mem::take(&mut cycle.stack_objects),
            ));
            let (base, frames, api) = self
                .threads
                .host_step_row(0, |value| remember(cycle, value));
            cycle.thread_work = Some(host_thread_charge(0, base, frames, api));
        }
    }

    // Process at most one gray object per indivisible propagation charge.
    // Add edges at discovery, so aliases and cycles cost only one visit.
    #[cfg(feature = "c-host")]
    fn propagate_host_objects(&mut self, mut left: usize) -> bool {
        let cycle = &mut self.collector.cycle;
        if cycle.entered {
            return left != 0;
        }
        let slots = |id: usize| self.peer.as_ref()?.objects.get(&id).map(|object| object.2);
        let discover =
            |next: Object, visited: &mut BTreeSet<Object>, pending: &mut Vec<HostGray>| {
                match next {
                    // Light C functions have no separately swept object.
                    Object::Function(id)
                        if self.callback_slots.get(&id).is_none_or(Vec::is_empty)
                            && !self.byte_functions.contains_key(&id)
                            && self.functions.get(id).is_none_or(Option::is_none) =>
                    {
                        return;
                    }
                    Object::Thread(0) => return,
                    _ => {}
                }
                if !visited.insert(next) {
                    return;
                }
                // Without user values Lua marks the metatable immediately.
                // The userdata is swept but never enters the gray queue.
                if let Object::Table(id) = next
                    && slots(id) == Some(0)
                {
                    if let Some(&mt) = self.metatables.get(&id)
                        && visited.insert(Object::Table(mt))
                    {
                        pending.push(HostGray::Arena(Object::Table(mt)));
                    }
                } else {
                    pending.push(HostGray::Arena(next));
                }
            };
        while left != 0 {
            let Some(object) = cycle.pending.pop() else {
                if let Some(charge) = cycle.thread_work.take() {
                    left = left.saturating_sub(charge);
                    for root in cycle.stack_objects.drain(..) {
                        discover(root, &mut cycle.visited, &mut cycle.pending);
                    }
                    continue;
                }
                cycle.entered = true;
                return left > 1;
            };
            let object = match object {
                HostGray::Prototype(charge, children) => {
                    left = left.saturating_sub(charge);
                    for child in children {
                        cycle.discover_prototype(child);
                    }
                    continue;
                }
                HostGray::Arena(object) => object,
            };
            let mut enqueue = |next: Object| discover(next, &mut cycle.visited, &mut cycle.pending);
            let id = match object {
                Object::Table(id) => id,
                Object::Function(id) => {
                    let lowered;
                    let captures = if let Some(captures) = self.callback_slots.get(&id) {
                        captures
                    } else {
                        let function = if let Some(byte) = self.byte_functions.get(&id) {
                            byte.as_ref()
                        } else if let Some(Some(source)) = self.functions.get(id) {
                            let Ok(frame) = source.compile_frame() else {
                                continue;
                            };
                            lowered = frame;
                            &lowered
                        } else {
                            continue;
                        };
                        queue_prototype(function, cycle);
                        for cell in &function.upvalues {
                            cycle
                                .cells
                                .entry(Rc::as_ptr(cell))
                                .or_insert_with(|| Rc::downgrade(cell));
                        }
                        &function.upvalues
                    };
                    left = left.saturating_sub(1 + captures.len());
                    for slot in captures {
                        let Ok(value) = slot.try_borrow() else {
                            continue;
                        };
                        if let Value::Bytes(bytes) = &*value {
                            cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                        } else if let Some(child) = Object::from_value(&value) {
                            discover(child, &mut cycle.visited, &mut cycle.pending);
                        }
                    }
                    continue;
                }
                Object::Thread(id) => {
                    if let Some((_, charge, roots)) =
                        cycle.running.take_if(|(thread, _, _)| *thread == id)
                    {
                        left = left.saturating_sub(charge);
                        for root in roots {
                            enqueue(root);
                        }
                        continue;
                    }
                    let (base, frames, api) = self.threads.host_step_row(id, |value| {
                        if let Value::Bytes(bytes) = value {
                            cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                        } else if let Some(child) = Object::from_value(value) {
                            enqueue(child);
                        }
                    });
                    left = left.saturating_sub(host_thread_charge(0, base, frames, api));
                    continue;
                }
            };
            let table = &self.tables[id];
            let user_slots = slots(id);
            let work = user_slots.map_or_else(|| table.traversal_work(), |n| 1 + n);
            left = left.saturating_sub(work);
            let mut weak = (false, false);
            if let Some(&mt) = self.metatables.get(&id) {
                enqueue(Object::Table(mt));
                if user_slots.is_none()
                    && let Some(Value::Bytes(mode)) = self.tables[mt].get(&Key::literal(b"__mode"))
                {
                    weak = edges::weak_mode(&mode);
                }
            }
            if table.is_range() {
                continue;
            }
            for (key, value) in table.stored_entries() {
                // String objects are swept but never queued as gray.
                if let Key::Bytes(bytes) = &key {
                    cycle.strings.record(bytes.clone());
                }
                if let Value::Bytes(bytes) = value {
                    cycle.strings.record(super::ByteKey::Shared(bytes.clone()));
                }
                let weak_key = weak.0 && Object::from_key(&key).is_some();
                if !weak.0
                    && let Some(k) = Object::from_key(&key)
                {
                    enqueue(k);
                }
                if !weak.1
                    && !weak_key
                    && let Some(v) = Object::from_value(value)
                {
                    enqueue(v);
                }
            }
        }
        false
    }"""
        if rust.count(propagation) != 1:
            raise ValueError("review initial costs, table discovery and entry to atomic")
        annotated = """        while cursor < costs.len() && budget != 0
            invariant
                start <= cursor,
                cursor == start || cursor <= costs.len(),
                budget <= initial,
                cursor == start ==> budget == initial,
                cursor > start ==> initial > 0 && start < costs.len(),
                ({
                    let spent = work_sum(costs@,start as int,cursor as int);
                    budget == if spent >= initial { 0int } else { initial-spent }
                }),
                forall |i:int| start <= i < cursor ==>
                    #[trigger] work_sum(costs@,start as int,i) < initial,
            decreases costs.len()-cursor,
        {
            assert(work_sum(costs@,start as int,cursor+1)
                == work_sum(costs@,start as int,cursor as int) + costs@[cursor as int]);
"""
        if verus.count(annotated) != 1:
            raise ValueError("review work prefix annotations")
        verus = verus.replace(annotated, "        while cursor < costs.len() && budget != 0 {\n")
    if model == "fragments/host_budget":
        signature = f"    pub(super) fn {name}("
        if verus.count(signature) != 1:
            raise ValueError("review shared host budget visibility")
        verus = verus.replace(signature, f"    fn {name}(")
    if name == "all_sweeps":
        for line in ("        assert(ordinary==ordinary_items(objects as int,separate,candidates));",
                     "        assert(a+b+c+4<=usize::MAX);"):
            if verus.count(line) != 1:
                raise ValueError("review sweep saturation assertions")
            verus = verus.replace(line + "\n", "")
    if name == "step_credit":
        host = """    pub(super) fn host_gc_step(&mut self, size: i64) -> bool {
        if self.collector.mode == Mode::Generational {
            self.gc_step(0);
            return false;
        }
        let c = &mut self.collector;
        if let Some(credit) = c.after_atomic {
            let left = step_credit(credit, c.debt as u64, size);
            c.debt = 0;
            if left > 0 {
                c.after_atomic = Some(left);
                return false;
            }
        }
        let work = (c.stepsize / 8).saturating_mul(c.stepmul) / 100;
        if work == 0 {
            self.collect_live();
            return true;
        }
        c.debt = 0;
        if !c.cycle.costs.is_empty() || (c.after_atomic.is_none() && c.work.is_empty()) {
            c.after_atomic = Some(c.stepsize as u64);
            let (next, left) = advance_work(&c.cycle.costs, c.cycle.cursor, work);
            c.cycle.cursor = next;
            if !self.propagate_host_objects(left) {
                return false;
            }
            // Each sweep list costs at least one batch and a transition.
            // Finish the sweep before reporting a pause, even if there
            // are no unreachable objects in the Rust arena.
            // The first surviving allgc entry is paid during atomic.
            // The main thread balances that subtraction.
            let ordinary = self
                .collector
                .cycle
                .visited
                .len()
                .saturating_add(std::mem::take(&mut self.collector.parser_tables))
                .saturating_add(self.collector.cycle.prototypes.len())
                .saturating_add(self.collector.cycle.cells.len())
                .saturating_add(self.collector.cycle.strings.count());
            // Registered objects live on finobj, not allgc. Unreachable
            // ones move to tobefnz during atomic before any callback.
            let separate = self
                .finalizers
                .order
                .iter()
                .chain(&self.finalizers.deferred)
                .filter(|&&id| self.collector.cycle.visited.contains(&Object::Table(id)))
                .count();
            self.collector.cycle = HostCycle {
                defer_callbacks: true,
                ..HostCycle::default()
            };
            let recent = std::mem::take(&mut self.collector.recent_slots);
            self.mark_live(false);
            self.collector.cycle.defer_callbacks = false;
            // entersweep skips the dead head of allgc to reach a stable
            // live cursor. The candidate vector is in arena order, not
            // allocation order. Move just the known dead suffix to its end.
            let work = &mut self.collector.work;
            let dead: BTreeSet<_> = work.iter().copied().collect();
            let leading: BTreeSet<_> = recent
                .into_iter()
                .rev()
                .map(Object::Table)
                .take_while(|x| dead.contains(x))
                .collect();
            if !leading.is_empty() {
                work.retain(|x| !leading.contains(x));
                work.extend(leading.iter().copied());
                self.sweep_objects(leading.len(), false);
            }
            self.collector.cycle.sweep_steps = all_sweeps(
                ordinary,
                separate,
                self.collector.work.len(),
                self.finalizers.order.len(),
                self.finalizers.deferred.len(),
            );
            return false;
        }
        let (next, available, budget) = sweep_batches(work, c.cycle.sweep_steps);
        c.cycle.sweep_steps = next;
        // Sweep counts objects, not their fields. The marking pass
        // already paid for scanning the live table entries.
        self.sweep_objects(budget, false);
        // Each indivisible finalizer costs ten units. A call consuming
        // the last unit leaves the transition to pause for the next step.
        let pending = self.finalizers.deferred.len();
        let count = callback_starts(available, pending);
        let mut charged = count;
        if count != 0 {
            let mut later = std::mem::take(&mut self.finalizers.deferred);
            let ready = later.split_off(pending - count);
            self.finalize(ready);
            // A failed minimum-stack reservation returns the whole batch
            // to the queue and enters pause without running a callback.
            if !self.finalizers.deferred.is_empty() {
                charged = 0;
            }
            later.append(&mut self.finalizers.deferred);
            self.finalizers.deferred = later;
        }
        let done = sweep_pause(available, charged) && self.collector.work.is_empty();
        self.collector.after_atomic = (!done).then_some(self.collector.stepsize as u64);
        done
    }"""
        if rust.count(host) != 1:
            raise ValueError("review host credit and sweep quota against host_to_pause")
    if name == "combine_finalizers":
        dispatch = """    fn finalize(&mut self, pending: Vec<usize>) {
        let pending = combine_finalizers(pending, &mut self.finalizers.deferred);
        if pending.is_empty() {
            return;
        }
        if self.finalizers.busy || (self.test_heap.is_some() && self.reserve_finalizer().is_err()) {
            self.finalizers.deferred = pending;
            return;
        }
        #[cfg(feature = "c-host")]
        if !self.reserve_host_finalizers().unwrap_or(false) {
            self.finalizers.deferred = pending;
            return;
        }
        let original = self.pending_error.take();
        // Finalizer errors are warnings. Keep them out of any enclosing
        // message handler, including its overflow traceback position.
        let failed = self.debug_state.failed.take();
        let failed_at = self.debug_state.failed_at.take();
        let overflow_site = self.debug_state.overflow_site.take();
        let busy = begin_finalization(&mut self.finalizers.busy, &mut self.debug_state.busy);
        let mut exit = None;
        let mark = self.roots.mark();
        self.finalizers.interrupted = false;
        let mut pending = pending;
        while let Some(id) = pending.pop() {
            self.finalizers.set_registered(id, false);"""
        restored = """        self.finalizers.busy = false;
        self.pending_error = original;
        self.debug_state.failed = failed;
        self.debug_state.failed_at = failed_at;
        self.debug_state.overflow_site = overflow_site;
    }"""
        if rust.count(dispatch) != 1 or rust.count(restored) != 1:
            raise ValueError("review deferred finalizer retry, dispatch and handler restoration")
        batch = rust.split(dispatch, 1)[1].split(restored, 1)[0]
        if "return" in batch or "?" in batch:
            raise ValueError("review early exits before handler restoration")
    if name == "pop_mark":
        readers = (ROOT / "src/reader.rs").read_text(encoding="utf8")
        reader_roots = """    pub(super) fn roots(&self) -> impl Iterator<Item = usize> {
        [
            self.file_metatable,
            self.stdin_id,
            self.stderr_id,
            self.input,
            self.output,
        ]
        .into_iter()
        .flatten()
    }"""
        remove_reader = """    pub(super) fn remove(&mut self, id: usize) {
        #[cfg(feature = "c-host")]
        self.host_streams.remove(&id);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.c_files.remove(&id);
        // The in-memory output stream may have been replaced by io.output
        // without an explicit close. Publish any pending bytes on collection.
        if let Some(handle) = self.handles.remove(&id)
            && self.virtual_sinks
            && let Some(cursor) = handle.borrow_mut().as_mut()
        {
            let _ = cursor.flush(self.writer.as_ref());
        }
        if self.stdin_id == Some(id) {
            self.stdin_id = None;
        }
    }"""
        if readers.count(remove_reader) != 1:
            raise ValueError("review reader binding removal, flush and stdin reset")
        if readers.count(reader_roots) != 1:
            raise ValueError("review optional reader roots and flattening order")
        # Scan order, before/after marking and the pending-map update
        # are part of the bridge to the runtime trace in mark.rs.
        wiring = """    fn trace_live(&mut self, full: bool, stop_before_atomic: bool) {
        for slot in linked_bootstrap() {
            TableSlot::force(&self.tables[slot.id()]);
        }
        let mut queue: Vec<_> = self.exported.iter().copied().collect();
        queue.extend(self.roots.objects.iter().copied());
        #[cfg(feature = "c-host")]
        for stack in &self.roots.host_stacks {
            queue.extend(stack.objects.iter().copied());
        }
        for extra in &self.roots.extras {
            queue.extend(extra.borrow().iter().filter_map(Object::from_value));
        }
        for slot in &self.roots.slots {
            queue.extend(Object::from_value(&slot.borrow()));
        }
        queue.extend(self.pending_error.as_ref().and_then(Object::from_value));
        queue.extend(self.debug_state.stack.iter().filter_map(Object::from_value));
        self.debug_state
            .trace_protected(|value| queue.extend(Object::from_value(value)));
        queue.push(Object::Table(0));
        queue.extend(
            self.primitive_metatables
                .iter()
                .flatten()
                .copied()
                .map(Object::Table),
        );
        queue.push(Object::Thread(0));
        queue.push(Object::Table(self.stdout_id));
        queue.extend(self.readers.roots().map(Object::Table));
        queue.push(Object::Table(self.registry));
        queue.extend(self.modules.map(Object::Table));
        queue.extend(self.finalizers.deferred.iter().copied().map(Object::Table));
        let minor = !full && self.collector.mode == Mode::Generational && !self.collector.major;
        if minor {
            queue.extend(self.collector.old.iter().copied());
        }
        let mut marked = BTreeSet::new();
        let mut weak_tables = Vec::new();
        let mode_key = Key::literal(b"__mode");
        let mut pending: BTreeMap<Object, Vec<Object>> = BTreeMap::new();
        let mut finalizing = Vec::new();
        loop {
            while let Some((obj, fresh)) = pop_mark(&mut queue, &mut marked, &mut pending) {
                if !fresh {
                    continue;
                }
                match obj {
                    Object::Table(id) => {
                        let mut weak_keys = false;
                        let mut weak_values = false;
                        if let Some(&mt) = self.metatables.get(&id) {
                            queue.push(Object::Table(mt));
                            if let Some(Value::Bytes(mode)) = self.tables[mt].get(&mode_key) {
                                (weak_keys, weak_values) = edges::weak_mode(&mode);
                            }
                        }
                        let Some(table) = TableSlot::get(&self.tables[id]) else {
                            continue;
                        };
                        if weak_keys || weak_values {
                            weak_tables.push((id, weak_values));
                        }
                        for (key, value) in table.stored_entries() {
                            let (strong, target) = edges::entry_edges(
                                weak_keys,
                                weak_values,
                                Object::from_key(&key),
                                Object::from_value(value),
                                |k| marked.contains(&k),
                            );
                            queue.extend(strong);
                            match target {
                                edges::Target::Skip => {}
                                edges::Target::Ready(v) => queue.push(v),
                                edges::Target::Wait(k, v) => defer_value(&mut pending, k, v),
                            }
                        }
                    }
                    Object::Thread(id) => {
                        #[cfg(feature = "c-host")]
                        if !stop_before_atomic && let Some(frame) = self.threads.failed_lua(id) {
                            frame.clear_error_tail();
                        }
                        self.threads
                            .trace(id, |v| queue.extend(Object::from_value(v)));
                    }
                    Object::Function(id) => {
                        if let Some(thread) = self.threads.wrapper(id) {
                            queue.push(Object::Thread(thread));
                        }
                        if let Some(slots) = self.callback_slots.get(&id) {
                            for slot in slots {
                                queue.extend(Object::from_value(&slot.borrow()));
                            }
                        }
                        if let Some(f) = self.byte_functions.get(&id) {
                            for slot in &f.upvalues {
                                queue.extend(Object::from_value(&slot.borrow()));
                            }
                        }
                        if let Some(closure) = &self.functions[id] {
                            for slot in closure.locals.values() {
                                queue.extend(Object::from_value(&slot.borrow()));
                            }
                        }
                    }"""
        code = re.sub(r"(?m)^ *//[^\n]*\n", "", rust)
        if code.count(wiring) != 1:
            raise ValueError("collector root, pop or object edge dispatch changed")
        atomic = """            if stop_before_atomic {
                if let Some(obs) = &mut self.collector.observations {
                    obs.pause_before_atomic(marked)
                }
                return;
            }
            if !finalizing.is_empty() {
                break;
            }
            self.collector.finish_mark(full, minor, marked.len());
            if !full && self.collector.mode == Mode::Generational {
                self.collector.old.clone_from(&marked);
            } else {
                self.collector.old.clear();
            }
            let unchanged = matches!(
                &self.finalizers.order,
                Cow::Borrowed(ids) if ids.iter().all(|&id| marked.contains(&Object::Table(id)))
            );
            if !unchanged {
                self.finalizers.order.to_mut().retain(|&id| {
                    pend_finalizer(id, marked.contains(&Object::Table(id)), &mut finalizing)
                });
            }
            if finalizing.is_empty() {
                break;
            }
            for &(id, weak_values) in &weak_tables {
                if weak_values {
                    self.tables[id].retain(|_, v| {
                        edges::endpoint_live(Object::from_value(v), |o| marked.contains(&o))
                    });
                }
            }
            queue.extend(finalizing.iter().copied().map(Object::Table));"""
        if code.count(atomic) != 1:
            raise ValueError("finalizer batch, weak clearing or mark restart changed")
        complement = """        for (id, _) in weak_tables {
            if self.tables[id].is_range() {
                continue;
            }
            self.tables[id].retain(|key, value| {
                edges::endpoint_live(Object::from_key(key), |k| marked.contains(&k))
                    && edges::endpoint_live(Object::from_value(value), |v| marked.contains(&v))
            });
        }
        #[cfg(feature = "c-host")]
        self.collector.recent_slots.clear();
        self.threads
            .retain(|id| marked.contains(&Object::Thread(id)));
        let tables = self.tables.len();
        let functions = self.functions.len();
        if self.free_tables.len() + self.free_functions.len() > 512 {
            let mut candidates = vec![true; tables + functions];
            for &id in &self.free_tables {
                candidates[id] = false
            }
            for &id in &self.free_functions {
                candidates[tables + id] = false
            }
            for obj in marked {
                if let Some(slot) = edges::slot(tables, obj) {
                    candidates[slot] = false;
                }
            }
            self.collector.work.extend(
                candidates
                    .into_iter()
                    .enumerate()
                    .filter(|(_, dead)| *dead)
                    .map(|(i, _)| edges::object(tables, i)),
            );
        } else {
            marked.extend(self.free_tables.iter().copied().map(Object::Table));
            marked.extend(self.free_functions.iter().copied().map(Object::Function));
            self.collector.work.extend(
                (0..tables)
                    .map(Object::Table)
                    .chain((0..functions).map(Object::Function))
                    .filter(|obj| !marked.contains(obj)),
            );
        }"""
        if code.count(complement) != 1:
            raise ValueError("weak endpoint retention, thread filtering or sweep exclusions changed")
        sweep = """    fn sweep(&mut self, remaining: usize) {
        self.sweep_objects(remaining, true);
    }

    fn sweep_objects(&mut self, mut remaining: usize, charge_fields: bool) {
        while remaining != 0 {
            let Some(obj) = self.collector.work.pop() else {
                break;
            };
            remaining -= 1;
            #[cfg(feature = "c-host")]
            if let Some(peer) = &mut self.peer {
                peer.forget_identity(obj);
            }
            match obj {
                Object::Table(id) => {
                    if charge_fields {
                        remaining = remaining.saturating_sub(self.tables[id].len());
                    }
                    self.tables[id].clear();
                    self.metatables.remove(&id);
                    if let Some(test) = &mut self.test_heap {
                        test.forget(id);
                    }
                    #[cfg(feature = "c-host")]
                    if let Some(peer) = &mut self.peer
                        && let Some((handle, _, _)) = peer.objects.remove(&id)
                    {
                        peer.disposed
                            .push(handle.wire(super::host_lifetime::Kind::Userdata));
                    }
                    self.readers.remove(id);
                    self.free_tables.push(id);
                }
                Object::Function(id) => {
                    self.functions[id] = None;
                    self.callbacks.remove(&id);
                    self.callback_slots.remove(&id);
                    self.api_closures.remove(&id);
                    self.threads.forget_wrapper(id);
                    self.byte_functions.remove(&id);
                    self.upvalue_ids.joined.remove(&id);
                    self.free_functions.push(id);
                }
                Object::Thread(_) => {} // detached atomically during marking
            }
        }
        #[cfg(feature = "c-host")]
        if let Some(peer) = &mut self.peer {
            peer.swept = true;
        }
    }"""
        collect = """        self.sweep(usize::MAX);
        self.collector.debt = 0;
        self.mark_live(true);
        self.sweep(usize::MAX);"""
        if code.count(collect) != 1:
            raise ValueError("review full collection mark and sweep ordering")
        if code.count(sweep) != 1:
            raise ValueError("sweep budget, cleanup or free-list transfer changed")
        storage = (ROOT / "src/storage.rs").read_text(encoding="utf8")
        reset = """    pub(super) fn clear(&mut self) {
        *self = Self::new();
    }
    pub(super) fn len(&self) -> usize {
        self.live
    }"""
        empty = """    pub(super) fn new() -> Self {
        Self::default()
    }"""
        if (storage.count(reset) != 1 or storage.count(empty) != 1
                or "#[derive(Default)]\npub(super) struct Table {" not in storage
                or "    live: usize," not in storage):
            raise ValueError("review sweep length and empty table projection")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        table_alloc = """    fn alloc(&mut self) -> usize {
        if let Some(id) = self.free_tables.pop() {
            if id <= Builtin::Os.id() {
                self.original_libraries = false;
            }
            return id;
        }
        let id = self.tables.len();
        self.tables.push(TableSlot::default());
        id
    }"""
        function_alloc = """    fn alloc_function(&mut self, closure: Option<Rc<Closure>>) -> usize {
        if let Some(id) = self.free_functions.pop() {
            self.functions[id] = closure;
            id
        } else {
            self.functions.push(closure);
            self.functions.len() - 1
        }
    }"""
        if vm.count(table_alloc) != 1 or vm.count(function_alloc) != 1:
            raise ValueError("table or function arena reuse changed")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        trace = """    pub(super) fn trace(&self, id: usize, mut visit: impl FnMut(&Value)) {
        #[cfg(feature = "c-host")]
        if let Some(values) = self.peer_prefix.get(&id) {
            values.iter().for_each(&mut visit);
        }
        #[cfg(feature = "c-host")]
        if let Some(failure) = &self.peer_failure
            && failure.id == id
        {
            failure.failed_calls.iter().for_each(&mut visit);
            if let Some(frame) = &failure.require_frame {
                frame.trace(&mut visit);
            }
            #[cfg(target_os = "linux")]
            for frame in &failure.bridge_frames {
                frame.trace(&mut visit);
            }
            for frame in &failure.deferred {
                frame.trace(&mut visit);
            }
        }
        if let Some(values) = self.test_slots.get(&id) {
            values.iter().for_each(&mut visit);
        }
        if let Some(debug) = self.debug.get(&id) {
            if let Some(frame) = debug.locals.last() {
                for (_, slot) in frame.bindings.iter() {
                    visit(&slot.borrow());
                }
            }
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            for marker in &debug.require_closers {
                visit(&marker.borrow());
            }
            #[cfg(feature = "c-host")]
            if let Some(base) = debug.require_base
                && let Some(callers) = debug.locals.get(base..debug.locals.len().saturating_sub(1))
            {
                for frame in callers {
                    frame.trace_caller(&mut visit);
                }
            }
            debug.trace_protected(&mut visit);
            for value in &debug.stack {
                visit(value);
            }
        }
        let stack = match self.states.get(&id) {
            Some(State::New(f)) => return visit(f),
            Some(State::Failed(stack, e, _)) => {
                visit(e);
                stack
            }
            Some(State::Suspended(stack)) => stack,
            _ => return,
        };
        for activation in stack {
            match activation {
                Activation::Lua(f) => f.trace(&mut visit),
                Activation::Api(f) => f.trace(&mut visit),
                Activation::Substitution(f) => f.trace(&mut visit),
                Activation::Closing(handler, _) => visit(handler),
                Activation::Protected(Some(handler), _) => handler.trace(&mut visit),
                Activation::Pairs(row) => {
                    for (_, slot) in row.0.iter() {
                        visit(&slot.borrow());
                    }
                }
                Activation::Forward | Activation::Protected(None, _) => {}
                #[cfg(feature = "c-host")]
                Activation::Call(_) => {}
            }
        }
    }"""
        if re.sub(r"(?m)^ *//[^\n]*\n", "", coroutine).count(trace) != 1:
            raise ValueError("thread slot or activation trace changed")
        caller_trace = """    pub(super) fn trace_caller(&self, visit: &mut impl FnMut(&Value)) {
        for (_, slot) in self.bindings.iter() {
            visit(&slot.borrow());
        }
        if let Some(extra) = &self.extra {
            extra.borrow().iter().for_each(visit);
        }
    }"""
        if (ROOT / "src/locals.rs").read_text(encoding="utf8").count(caller_trace) != 1:
            raise ValueError("restored native caller slot or vararg trace changed")
        thread_filter = """    pub(super) fn retain(&mut self, mut live: impl FnMut(usize) -> bool) {
        self.states.retain(|id, _| live(*id));
        self.debug.retain(|id, _| live(*id));
        self.test_slots.retain(|id, _| live(*id));
        #[cfg(feature = "c-host")]
        self.peer_prefix.retain(|id, _| live(*id));
    }

    pub(super) fn wrapper(&self, id: usize) -> Option<usize> {
        self.wrappers.get(&id).copied()
    }"""
        next_id = 'self.threads.next = self.threads.next.checked_add(1).ok_or("too many threads")?;'
        if (coroutine.count(thread_filter) != 1 or coroutine.count(next_id) != 2
                or coroutine.count("self.threads.next =") != 2
                or coroutine.count("let id = self.threads.next;") != 2):
            raise ValueError("thread map retention, wrapper resolution or monotonic IDs changed")
        frame = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        if frame.count("""    pub(super) fn trace(&self, visit: &mut impl FnMut(&Value)) {
        if let Some(id) = self.owner {
            visit(&Value::Function(id));
        }
        for cell in self.regs.iter().chain(self.direct_captures()) {
            visit(&cell.borrow());
        }
        if let Some(extra) = &self.varargs {
            extra.borrow().iter().for_each(&mut *visit);
        }
        for cell in &self.closers.values {
            visit(&cell.borrow());
        }
    }""") != 1:
            raise ValueError("review bytevm roots against trace_frame")
        frame = (ROOT / "src/test_api.rs").read_text(encoding="utf8")
        if frame.count("""    pub(super) fn trace(&self, mut visit: impl FnMut(&Value)) {
        #[cfg(feature = "c-host")]
        self.visit_peer_values(&mut visit);
        #[cfg(not(feature = "c-host"))]
        self.slots.values.iter().for_each(&mut visit);
        self.trace_contents(visit);
    }

    pub(super) fn activate(&self, roots: &mut super::gc::Roots) {
        #[cfg(feature = "c-host")]
        if let Some(prefix) = &self.prefix {
            for (_, cell) in prefix.cells.iter() {
                roots.slot(cell);
            }
        } else if self.peer.is_some() {
            roots.host_stack(&self.slots);
        } else {
            roots.values(&self.slots.values);
        }
        #[cfg(not(feature = "c-host"))]
        roots.values(&self.slots.values);
        self.trace_contents(|value| roots.value(value));
    }

    // A resumed C continuation now owns both rows on its editable API
    // stack. The suspended row must stop rooting the old values.
    pub(super) fn prepare_resume(&self, roots: &mut super::gc::Roots, values: &[Value]) {
        #[cfg(feature = "c-host")]
        if self.peer.is_some() {
            roots.clear_host_stack(&self.slots);
            return;
        }
        roots.values(values);
    }

    fn trace_contents(&self, mut visit: impl FnMut(&Value)) {
        for slot in &self.slots.upvalues {
            visit(&slot.borrow());
        }
        if let Some(values) = &self.returning {
            values.iter().for_each(&mut visit);
        }
        self.close.iter().for_each(|(_, v)| visit(v));
    }""") != 1:
            raise ValueError("review test_api roots against trace_frame")
    if name == "bind_slots":
        clauses = """        while slots.len() < items.len()
            invariant
                slots.len()<=items.len(),
                forall |j:int| 0<=j<slots.len() ==> valid(#[trigger] items@[j],registers@,inherited@),
                forall |j:int| 0<=j<slots.len() ==> #[trigger] slots@[j]==bound(items@[j],registers@,inherited@),
            decreases items.len()-slots.len(),
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("bind_slots annotations changed")
        verus = verus.replace(clauses, "        while slots.len() < items.len() {")
        call = "let upvalues = bind_slots(&proto.upvalues, &r.regs, self.live_upvalues(r))?;"
        if rust.count(call) != 1:
            raise ValueError("closure binding inputs changed")
    if name == "add_name":
        rust = rust.replace("fn add_name(names: &mut HashSet<String>, name: &str) {",
                            "fn add_name(names: &mut HashSet<String>, name: &str) -> () {")
        verus = verus.replace("        let ghost k = key;\n", "")
        # The proof after insertion reasons about the pre-move string.
        verus, n = re.subn(r"^        proof \{\n(?:(?!^        \}).)*?^        \}\n",
                           "", verus, flags=re.M | re.S)
        if n != 1:
            raise ValueError("add_name post-insertion proof changed")
    if name == "copy_outer":
        clauses = """        loop
            invariant
                hash_set_inv(&out),
                !found(&out,"_ENV"@),
                forall |n:Seq<char>| n!="_ENV"@ ==> found(names,n)==(found(&out,n)||seen(it.remaining(),n)),
            decreases it.remaining().len(),
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("copy_outer annotations changed")
        verus = verus.replace(clauses, "        loop {")
        for stmt in ("        proof { covers(names,it.remaining()); }",
                     "            let ghost before = it.remaining();",
                     "                assert(before.len()==0);",
                     "            assert(before =~= seq![name]+it.remaining());"):
            if verus.count(stmt) != 1:
                raise ValueError("copy_outer iterator proof changed")
            verus = verus.replace(stmt + "\n", "")
    if name == "child_environment":
        loops = ("""        while i < captures.len()
            invariant hash_set_inv(&out), i<=captures.len(),
                forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                    || prefix_captured(captures@,i as int,n))),
            decreases captures.len()-i,
        {""", """        while j < locals.len()
            invariant hash_set_inv(&out), j<=locals.len(),
                forall |n:Seq<char>| found(&out,n)==(n!="_ENV"@ && (found(outer,n)
                    || prefix_captured(captures@,captures.len() as int,n)
                    || prefix_local(locals@,j as int,n))),
            decreases locals.len()-j,
        {""")
        for loop in loops:
            if verus.count(loop) != 1:
                raise ValueError("child_environment annotations changed")
            verus = verus.replace(loop, loop.splitlines()[0] + " {")
    if name == "hidden_offset":
        original = """    pub(super) fn enter_hidden(&mut self, count: usize) {
        self.hidden_fixed = u8::try_from(count).ok();
    }

    pub(super) fn trace_original(&self, visit: &mut impl FnMut(&Value)) {
        if let Some(slots) = &self.original {
            slots.iter().for_each(visit);
        }
    }

    #[cfg(feature = "c-host")]
    pub(super) fn original_function<'a>(&'a self, function: &'a Value) -> &'a Value {
        self.original.as_ref().map_or(function, |slots| &slots[0])
    }

    fn relocated(
        &mut self,
        function: &Value,
        index: usize,
        live: usize,
        label: &str,
        replacement: Option<Value>,
    ) -> Option<Values> {
        let fixed = self.hidden_fixed?;
        let (prefix, offset) = hidden_offset(index, live, fixed)?;
        if prefix {
            // Ordinary calls need no allocation. The first debugger write
            // makes the discarded prefix observable until this call ends.
            if self.original.is_none() && replacement.is_none() {
                let value = if offset == 0 {
                    function.clone()
                } else {
                    Value::Nil
                };
                return Some(vec![bytes(label), value]);
            }
            let slots = self.original.get_or_insert_with(|| {
                let mut slots = vec![Value::Nil; usize::from(fixed) + 1];
                slots[0] = function.clone();
                slots.into_boxed_slice()
            });
            return Some(edit_local(
                bytes(label),
                slots.get_mut(offset)?,
                replacement,
            ));
        }
        let mut values = self.extra.as_ref()?.borrow_mut();
        Some(edit_local(
            bytes(label),
            values.get_mut(offset)?,
            replacement,
        ))
    }"""
        debugger = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        if (rust.count(original) != 1
                or debugger.count("for (function, frame) in self.stack.iter().zip(&self.locals) {\n            frame.trace_original(&mut visit);") != 1
                or debugger.count("let saved_extra = hidden_arguments.then(|| {\n            frame.enter_hidden(count);") != 1):
            raise ValueError("review relocated vararg slot aliases and roots")
    if name == "temporary":
        host = (ROOT / "src/host_debug.rs").read_text(encoding="utf8")
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        if (host.count("vm.debug_local(write, &args, false)?") != 1
                or debug.count('self.debug_local(name == "debug.setlocal", args, true)') != 1
                or rust.count("if library && level == 0 && thread.is_none_or(|id| id == self.threads.current)") != 1
                or rust.count("if !temporary(index, raw.len(), write, thread.is_some())") != 1):
            raise ValueError("review level-zero debug-library argument selection")
    if name == "line_fields":
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        if (host.count("const MAX: usize = 1_000_000;") != 1
                or verus.count("const MAX:usize=1_000_000;") != 1
                or rust.count("let raw = integer(&n.borrow()).unwrap_or(0) as i32;") != 1
                or rust.count("let count = line_fields(raw)") != 1
                or rust.count("!self.line_stack(1, count)? || (count > 0 && !self.line_stack(count + 1, count + 20)?)") != 1
                or rust.count("let prefix = thread_prefix(&peer.call_bases, id);") != 1
                or rust.count("let Some(target) = frame_target(prefix, values, extra, capacity)") != 1
                or rust.count("args.extend(formats.iter().take(count).map(|v| v.borrow().clone()));") != 1
                or rust.count("args.resize(count + 1, Nil);") != 1):
            raise ValueError("review line generator stack limit and field padding")
    if name == "search_thread":
        package = (ROOT / "src/package.rs").read_text(encoding="utf8")
        if (rust.count("search_thread(self.threads.current).ok_or(") != 2
                or rust.count("send(Reply::SearchPath, tid, &[])?;") != 1
                or rust.count("send(Reply::Search, tid, &[])?;") != 1
                or package.count("let token = self.host_search_start()?;") != 1
                or package.count("let result = self.find_loader(name, &mut frame);") != 1
                or package.count("Self::host_search_end()?;") != 1
                or package.count("let data = self.require_slot(at(&found, 1));") != 1
                or package.count("let loaded = || frame.loaded.borrow().clone();") != 1):
            raise ValueError("review require's live slots and scoped buffer exchange")
    if name == "short_span":
        scan = r"""        while end < n && end < 45 && source[end] != b'\n'
            invariant
                n==source.len(),end<=n,end<=45,
                forall |j:int| 0<=j<end ==> #[trigger] source@[j]!=10,
            decreases n-end,
        {"""
        render = r"""pub(super) fn short_source(source: &[u8]) -> Vec<u8> {
    let (start, end, dots) = short_span(source);
    let text = &source[start..end];
    let mut result = if start != 0 {
        if dots {
            [b"...", text].concat()
        } else {
            text.to_vec()
        }
    } else {
        let mut result = b"[string \"".to_vec();
        result.extend_from_slice(text);
        if dots {
            result.extend_from_slice(b"...");
        }
        result.extend_from_slice(b"\"]");
        result
    };
    // A dumped prototype carries an explicit byte length. An embedded
    // zero ends the C result, after selecting the path suffix or line.
    result.truncate(crate::stdlib::option_name(&result).len());
    result
}"""
        if verus.count(scan) != 1 or rust.count(render) != 1:
            raise ValueError("review chunk identifier scan, suffix and C truncation")
        verus = verus.replace(scan, r"""        while end < n && end < 45 && source[end] != b'\n' {""")
    if name == "label_row":
        debug = (ROOT / "src/debug.rs").read_text()
        api = (ROOT / "src/host_debug.rs").read_text()
        if (debug.count("self.debug_query(name, args, true)") != 1
                or debug.count("""        let source_field = |label: std::rc::Rc<Vec<u8>>| {
            if publish && label.len() > crate::chunk::MAX_SHORT_STRING && opts.contains(&b'S') {
                Value::bytes((*label).clone())
            } else {
                Value::Bytes(label)
            }
        };""") != 1
                or debug.count(".map(source_field)") != 2
                or debug.count("""            let text = short_source(label);
            let short = if publish {
                Value::Bytes(self.source_labels.short_src(text))
            } else {
                Value::bytes(text)
            };
            self.set(id, Key::literal(b"short_src"), short);""") != 1
                or api.count("""            let values = vm.debug_query(
                "debug.getinfo",
                &[Thread(thread), target, Value::bytes(flags)],
                false,
            )?;""") != 1):
            raise ValueError("review full source publication and temporary C debug fields")
        owner = """    fn frame_identifier(
        &self,
        state: &DebugState,
        target: &Value,
        label: &std::rc::Rc<Vec<u8>>,
        field: bool,
    ) -> Option<std::rc::Rc<Vec<u8>>> {
        let closure = match target {
            Value::Function(id) => {
                if let Some(f) = self.byte_functions.get(id) {
                    if field {
                        return f.proto.constants.iter().find_map(|c| match c {
                            crate::chunk::Constant::Bytes(key) if key == label => Some(key.clone()),
                            _ => None,
                        });
                    }
                    let source = f
                        .proto
                        .source
                        .as_ref()
                        .is_some_and(|s| s.len() > crate::chunk::MAX_SHORT_STRING);
                    return f
                        .origin
                        .names
                        .iter()
                        .skip(usize::from(source))
                        .find(|s| *s == label)
                        .cloned();
                }
                self.functions.get(*id)?.as_ref()?
            }
            Value::Nil => state.root_chunk.as_ref()?,
            _ => return None,
        };
        closure.identifiers.as_ref()?.get(label).cloned()
    }"""
        parent = """                    let text = std::rc::Rc::new(label.to_vec());
                    if publish
                        && label.len() > crate::chunk::MAX_SHORT_STRING
                        && let Some(parent) = index.checked_sub(1)
                    {
                        let field = matches!(kind, "global" | "method" | "field");
                        name_owner =
                            self.frame_identifier(state, &state.stack[parent], &text, field);
                    }
                    name = Value::Bytes(text);"""
        publish = """        if let Some(owner) = name_owner {
            name = Value::Bytes(self.source_labels.intern(&owner));
        }"""
        if (debug.count(owner) != 1 or debug.count(parent) != 1 or debug.count(publish) != 1
                or debug.index(publish) < debug.index("self.source_labels.short_src(text)")):
            raise ValueError("review caller name ownership and publication order")
        cache = """impl Labels {
    pub(super) fn intern(&mut self, name: &Rc<Vec<u8>>) -> Rc<Vec<u8>> {
        let visible = crate::stdlib::option_name(name);
        if visible.len() <= crate::chunk::MAX_SHORT_STRING {
            // The short-string census already compares by content.
            return if visible.len() == name.len() {
                name.clone()
            } else {
                Rc::new(visible.to_vec())
            };
        }
        self.long(visible, name.as_ptr().addr() as u32)
    }

    // lua_pushstring sees a short_src buffer in the current lua_Debug.
    // Only the low address bits select a row. They are implementation
    // dependent, including across different call depths.
    #[inline(never)]
    pub(super) fn short_src(&mut self, text: Vec<u8>) -> Rc<Vec<u8>> {
        if text.len() <= crate::chunk::MAX_SHORT_STRING {
            return Rc::new(text);
        }
        let mut buffer = [0u8; 60];
        buffer[..text.len()].copy_from_slice(&text);
        self.long(&buffer[..text.len()], buffer.as_ptr().addr() as u32)
    }

    fn long(&mut self, visible: &[u8], address: u32) -> Rc<Vec<u8>> {
        let rows = self
            .0
            .get_or_insert_with(|| Box::new(std::array::from_fn(|_| Row::default())));
        let row = &mut rows[label_row(address)];
        for entry in row.iter() {
            if let Some(cached) = entry.upgrade()
                && cached.as_slice() == visible
            {
                return cached;
            }
        }
        // luaS_newlstr owns the source separately from load's argument.
        let source = Rc::new(visible.to_vec());
        row[1] = std::mem::replace(&mut row[0], Rc::downgrade(&source));
        source
    }
}"""
        if (rust.count(cache) != 1 or rust.count("const ROWS: usize = 53;") != 1
                or rust.count("type Row = [Weak<Vec<u8>>; 2];") != 1):
            raise ValueError("review source labels, weak hits and row replacement")
    if name == "object_reply":
        client = (ROOT / "c-host/client.c").read_text()
        if (rust.count('object_reply(wire, accepted, op == "objectready", data.is_empty())') != 1
                or client.count("int64_t id=accepted ? value : 0;") != 1
                or client.count('unsigned char reply[40]="objectready";') != 2
                or client.count("memcpy(reply+16,&id,sizeof(id));") < 1):
            raise ValueError("review object allocation replies")
    if name == "resize_token":
        checked = (ROOT / "c-host/reply_frame.h").read_text()
        client = (ROOT / "c-host/client.c").read_text()
        if (rust.count("resize_token(wire, result.is_ok())") != 1
                or rust.count("Reply::EndResize,") != 1
                or checked.count("pending > 0 && status == LX_END_RESIZE && !n &&") != 1
                or checked.count("(value == pending || value == -pending)") != 1
                or client.count("finish_resize(L,&pending,value>0);") != 1):
            raise ValueError("review C resize reply validation and commit selection")
    if name == "native_handle":
        client = (ROOT / "c-host/client.c").read_text(encoding="utf8")
        library = (ROOT / "src/host_libraries.rs").read_text(encoding="utf8")
        if (client.count('_Static_assert(sizeof(natives)/sizeof(*natives)==256,') != 1
                or client.count("uint64_t index=pointer_index(h);") < 1
                or rust.count("native_handle(index).ok_or_else") != 1
                or rust.count("let handle = self.native_id(name)?;") != 1
                or rust.count(".get(count(!handle)?)") != 1
                or library.count("const SEARCHERS: [&str; 4]") != 1
                or library.count("self.capture_native(function, name, Table(table))?;") != 1
                or library.count("self.package_function(name, table)?;") != 1
                or library.count('self.package_function("require", table)?;') != 1):
            raise ValueError("review native trampoline extent and closure registration")
        package = (ROOT / "src/package.rs").read_text(encoding="utf8")
        capture = """        let table = || cell.borrow().clone();
        let result = match name {
            "require" => {
                let argument = self.require_argument(&module, args);
                let loaded = self.lookup(Table(self.registry), bytes("_LOADED"))?;
                self.require_from(table, loaded, module, argument)?
            }"""
        cache = "let cached = self.lookup(loaded.clone(), name.clone());"
        miss = """        let cached = cached?;
        if truth(&cached) {
            return Ok(vec![cached]);
        }
        // A registry or cache __index may have redirected require's
        // upvalue. Resolve it only after the cache miss, like findloader.
        let searchers = self.lookup(package(), bytes("searchers"))?;"""
        if (library.count(capture) != 1 or package.count(miss) != 1
                or package.count(cache) != 1 or package.index(cache) > package.index(miss)
                or package.count("self.lookup(package(),") != 1
                or rust.count("self.call_package(name, &cell, &args)") != 1
                or rust.count("self.call_package(name, cell, &s.values)?") != 1):
            raise ValueError("review require's mutable cell and post-cache lookup")
        lines = (ROOT / "src/host_lines.rs").read_text(encoding="utf8")
        eof = """        if truth(&auto.borrow()) {
            // A stdio callback can redirect the iterator during the read.
            let file = owner.borrow().clone();
            self.read_io("reader.close", &[file])?;
        }"""
        if (lines.count("let [owner, n, auto, formats @ ..] = slots") != 1
                or lines.count(eof) != 1 or lines.index(eof) < lines.index("self.read_io_inner(")):
            raise ValueError("review line iterator EOF capture reads")
    if name == "next_upvalue":
        catalog = """        let key = std::rc::Rc::downgrade(slot);
        self.entries.retain(|(s, _)| s.strong_count() > 0);
        if let Some((_, id)) = self.entries.iter().find(|(s, _)| s.ptr_eq(&key)) {
            return Ok(Value::UpvalueId(*id));
        }
        self.next = next_upvalue(self.next).ok_or("upvalue identity limit")?;
        self.entries.push((key, self.next));
        Ok(Value::UpvalueId(self.next))"""
        if rust.count(catalog) != 1:
            raise ValueError("review upvalue ID liveness filter and token reuse")
    if name == "live_upvalues":
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        publish = "self.upvalue_ids.joined.insert(dest.function, slots);"
        updates = (
            "std::rc::Rc::make_mut(f).upvalues[dest.index] = src.slot;",
            "f.upvalues.clone()",
            "let mut slots = f.compile_frame()?.upvalues;",
            "let Some(cell) = slots.get_mut(dest.index) else {",
            "*cell = src.slot.clone();",
            "std::rc::Rc::make_mut(f).locals.insert(key.into(), src.slot);",
            publish,
        )
        join = debug.split('"debug.upvaluejoin" => {', 1)[-1].split("return Ok(vec![]);", 1)[0]
        if (verus.count(publish) != 1 or debug.count(publish) != 1
                or any(join.count(line) != 1 for line in updates)
                or [join.index(line) for line in updates] != sorted(join.index(line) for line in updates)):
            raise ValueError("review joined row publication")
        accesses = (
            "let value = self.live_upvalue(r, b)?.borrow().clone();",
            "self.live_upvalue(r, b)?.replace(r.read(a)?);",
            "if name == Opcode::Gettabup {\n                        self.live_upvalue(r, b)?.borrow().clone()",
            "if name == Opcode::Settabup {\n                        self.live_upvalue(r, a)?.borrow().clone()",
            'self.live_upvalues(frame)\n            .get(index)\n            .ok_or_else(|| "invalid upvalue".into())',
        )
        if any(rust.count(site) != 1 for site in accesses):
            raise ValueError("review joined closure access paths")
        methods = re.findall(r"^    fn live_upvalues<'a>\(.*?^    \}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError("expected a single live upvalue lookup")
        rust = dedent(methods[0])
    if name == "direct_captures":
        # failed_slots.rs models the zips and the representation comparison.
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        debug = (ROOT / "src/host_debug.rs").read_text(encoding="utf8")
        load = """        let count = self.regs.len().min(slots.len());
        for (cell, value) in self.regs.iter().zip(&mut slots[..count]) {
            *value = cell.borrow().clone();
        }
        slots[..count].to_vec()"""
        sync = """        for (i, (cell, value)) in self.regs.iter().zip(slots).enumerate() {
            let next = std::mem::replace(value, Value::Nil);
            if loaded
                .get(i)
                .is_none_or(|old| !super::host_api::unchanged(old, &next))
            {
                cell.replace(next);
            }
        }"""
        same = """    match (left, right) {
        (Float(a), Float(b)) => a.to_bits() == b.to_bits(),
        (Bytes(a), Bytes(b)) => Rc::ptr_eq(a, b),
        _ => left == right,
    }"""
        expose = """            let loaded = if (!current || self.depth == 0)
                && let Some(frame) = self.threads.failed_lua(id)
            {
                frame.load_error_slots(&mut stack.values)
            } else {
                vec![]
            };"""
        restore = """            if (!current || self.depth == 0)
                && let Some(frame) = self.threads.failed_lua(id)
            {
                frame.sync_error_slots(&mut stack.values, &loaded);
            }"""
        trim = """        if let Some(top) = &self.exposed_error {
            for cell in self.regs.iter().skip(top.get()) {
                cell.replace(Value::Nil);
            }
        }"""
        if (rust.count(trim) != 1 or rust.count("top.set(slots.len());") != 1
                or rust.count("self.exposed_error = Some(std::cell::Cell::new(self.regs.len()));") != 2):
            raise ValueError("review dead API register suffix during atomic marking")
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        handoff = """                frame.push(err);
                if let Some(State::Failed(_, saved, kind @ Failure::Runtime)) =
                    self.threads.states.get_mut(&id)
                {
                    *saved = Value::Nil;
                    *kind = Failure::Exposed;
                }"""
        select = """            Some(State::Failed(_, Value::Bytes(s), Failure::Memory)) => Some(s.clone()),
            Some(State::Failed(_, error, Failure::Runtime | Failure::Exposed)) => {
                // luaD_seterrorobj reads top - 1 for LUA_ERRRUN. If the
                // caller popped every slot, that is the failed function.
                let top = slots.last().or_else(|| {
                    if id == self.threads.current {
                        self.debug_state.stack.last()
                    } else {
                        self.threads
                            .debug
                            .get(&id)
                            .and_then(|state| state.stack.last())
                    }
                });
                if let Some(value) = top {
                    *error = value.clone();
                }"""
        replay = """        if self.peer.is_some() && id != self.threads.current {
            if self.threads.host_lua_status(id) == "normal" {
                return Err("cannot close a normal coroutine".into());
            }
            let exposed = matches!(
                self.threads.states.get(&id),
                Some(State::Failed(_, _, Failure::Exposed))
            );
            if (exposed || self.threads.visible_callback(id))
                && let Some(mut slots) = self.threads.test_slots.remove(&id)
            {
                if exposed {
                    if let Some(frame) = self.threads.failed_lua(id) {
                        let _ = frame.load_error_slots(&mut slots);
                    }
                    let _ = self.close_error(id, &slots);
                }
                self.threads.swap_peer_slots(id, &mut slots);
            }
            let result = self.close_target(id, id == 0, false)?;
            #[cfg(target_os = "linux")]
            self.host_reset_stack(id)?;
            self.threads.test_slots.remove(&id);
            return Ok(result);
        }
        self.close_target(id, false, false)"""
        if (threads.count(handoff) != 1 or threads.count(select) != 1
                or threads.count(replay) != 1 or threads.count("self.close_error(id, slots)") != 1):
            raise ValueError("review C resume error transfer and close-time top selection")
        if (rust.count(load) != 1 or rust.count(sync) != 1 or debug.count(same) != 1
                or host.count(expose) != 1 or host.count(restore) != 1
                or host.index(expose) > host.index(restore)):
            raise ValueError("review failed register stack and open cell reconciliation")
        source = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        collector = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        resolve = """        if let Some(current) = self.rebound(vm)
            && self.captured_slot(name, slot)
            && let Some(replacement) = current.locals.get(name)
        {
            return replacement;
        }
        slot"""
        refresh = """        self.mark = Some(
            vm.roots
                .frame(self.mark, &self.regs, self.direct_captures()),
        );
        if let Some(id) = self.owner {
            vm.roots.value(&Value::Function(id));
        }"""
        roots = """        if let Some(owner) = owner {
            self.objects.push(Object::Function(owner));
        } else {
            self.slots.extend(env.locals.values().cloned());
        }
        self.slots
            .extend(env.bindings.iter().map(|(_, s)| s.clone()));"""
        if (source.count(resolve) != 1 or collector.count(roots) != 1
                or rust.count(refresh) != 1 or rust.count("self.live_upvalue(r, ") != 4
                or source.count("env.resolve(self, name, slot)") < 3
                or source.count("env.rebound(self).is_none()") != 3
                or source.count("env.rebound(self).is_none()\n"
                                "                    && integer_body::execute(self, env,") != 1
                or source.count("env.rebound(self).is_none()\n"
                                "            && let Some(values) = self.simple_string_call(env,") != 1
                or source.count("env.rebound(self).is_none()\n"
                                "                        && transform.run(self, env,") != 1):
            raise ValueError("review capture binding identity or owner roots")
        methods = re.findall(r"^    fn direct_captures\(.*?^    \}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError("expected a single direct captures method")
        rust = dedent(methods[0])
    if name == "rewrite_conflict":
        dispatch = """        let (opcode, src) = match target {
            Place::Local(reg) => (Op::Move, reg),
            Place::Upvalue(id) => (Op::Getupval, id),
            _ => return Ok(()),
        };
        let mut save = false;
        for earlier in places {
            save |= rewrite_conflict(earlier, target, *next);
        }
        if save {
            self.register(*next)?;
            self.emit(opcode, *next, src, 0)?;
            *next += 1;
        }"""
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        capture = """                Opcode::Getupval => {
                    let value = self.live_upvalue(r, b)?.borrow().clone();
                    r.write(a, value)?;
                }"""
        if (rust.count(dispatch) != 1
                or rust.count("self.emit_k(op, a, b, c, false)") != 1
                or rust.count("frame_size(self.proto.max_stack, dest)") != 1
                or bytevm.count(capture) != 1
                or bytevm.count("Opcode::Move => r.write(a, r.read(b)?)?,") != 1):
            raise ValueError("review shared assignment temporary emission and dispatch")
    if name == "adjusted_arity":
        vm = "".join((ROOT / "src/vm.rs").read_text().split())
        emitter = "".join(rust.split())
        registers = "".join((ROOT / "src/bytevm.rs").read_text().split())
        if (vm.count("letrhs=self.roots.mark();letmutvalues=self.fixed_list(env,exprs,targets.len())?;") != 1
                or vm.count("values.resize(targets.len(),Value::Nil);letstart=self.stage_operands(None,&mutvalues,rhs);") != 1
                or vm.count("letresult=operation.finish(self);ifresult.is_err(){self.capture_operands();}self.restore_operands(start,None,&mutvalues);result?;") != 1
                or vm.count("Expr::Var(name)=>!env.locals.contains_key(name.as_str()),") != 1
                or registers.count("r.evaluate_visible(operation,Destination::Register(a),&mutself.debug_state,)?") != 2
                or registers.count("let(pc,limit)=metamethod_site(self.pc,usize::from(self.function.proto.max_stack),pair);") != 1
                or registers.count("r.evaluate_visible(operation,Destination::Discard,&mutself.debug_state)?") != 1
                or vm.count("for(i,place)inplaces.into_iter().enumerate().rev(){letvalue=at(&values,i);") != 1
                or vm.count("self.scalar_argument(env,expr,None,&mutout,base)?") != 1
                or emitter.count("letarity=adjusted_arity(count,i).ok_or(") != 1
                or emitter.count("ifself.multiple(expr,base+i,arity)?{returnOk(());}") != 1
                or emitter.count("self.adjust(values,next,places.len())?;") != 1
                or emitter.count("for(i,&place)inplaces.iter().enumerate().rev(){") != 2
                or emitter.count("letvalue=next+i;self.store(place,value)?;") != 1
                or emitter.count("self.emit(Op::Loadnil,base+exprs.len(),count-exprs.len()-1,0)?;") != 1):
            raise ValueError("review fixed arity, nil fill or reverse assignment stores")
    if name == "save_environment":
        compact = "".join(rust.split())
        emitter = "".join((ROOT / "src/codegen.rs").read_text().split())
        chunk = "".join((ROOT / "src/chunk.rs").read_text().split())
        parser = "".join((ROOT / "src/compiler.rs").read_text().split())
        dump = "".join((ROOT / "src/dump.rs").read_text().split())
        if (chunk.count("constMAX_SHORT_STRING:usize=40;") != 1
                or parser.count("iftokens>256{") != 1
                or parser.count("matchself.numeric_constant()?{crate::Value::Int(i)=>integer_key(i),_=>None,}") != 1
                or compact.count("selected.immediate_key().is_none()") != 1
                or compact.count("_=>index.immediate_key().is_none(),") != 1
                or emitter.count("ifletSome(index)=key.immediate_key(){") != 1
                or emitter.count("key.immediate_key().map(|i|(Op::Seti,usize::from(i)))") != 1
                or parser.count(".fields.get(&Rc::as_ptr(&info.statements))") != 1
                or parser.count(".insert(Rc::as_ptr(&statements),FieldPool::new());") != 1
                or dump.count("pool.get_or_init(||crate::codegen::inline_fields(&result.0.proto));") != 1
                or dump.count("matches!(pool.get(),Some(Some(names))if!names.contains(key))") != 1
                or emitter.count("ifproto.constants.len()<=256{returnNone;}") != 1
                or emitter.count("for(index,value)inproto.constants.iter().enumerate(){if!short_constant(index){break;}") != 1
                or emitter.count("names.insert(name.as_ref().clone());") != 1
                or emitter.count("letliterals=self.literals.get_or_insert_with(||{") != 1
                or emitter.count("index.insert(Literal::from(v),i);") != 1
                or emitter.count("*literals.entry(key).or_insert_with(||") != 1
                or emitter.count("iflen<=crate::chunk::MAX_SHORT_STRING&&short_constant(k){") != 1
                or compact.count("save_environment(captured,key.len(),wide)") != 1
                or compact.count("env.save_field(captured,name.as_bytes())") != 1
                or compact.count("letExpr::Var(name)=inner.fallthrough_operand()") != 1
                or compact.count("!matches!(key.fallthrough_operand(),Expr::Bytes(s)if!env.save_field(true,s))") != 1
                or compact.count("(stored,captured&&!index.deferred_key())") != 1
                or compact.count("letresult=self.assign_many(env,targets,exprs);") != 1
                or compact.count("Self::Staged(index)=>vm.debug_state.operands[index].1.clone(),") != 1
                or emitter.count("ifkey.deferred_key(){") != 1
                or compact.count("letresult=self.one(env,expr);self.roots.restore(mark);result?;returnOk(Operand::Live(slot.clone()));") != 1
                or emitter.count("ifletExpr::Var(name)=expr.fallthrough_operand()") != 1
                or emitter.count("letkey=key.fallthrough_operand();ifletExpr::Bytes(bytes)=key{") != 1
                or parser.count('key_falls_through(*op=="and",lhs.key_truth())') != 2
                or parser.count("whileletSelf::Paren(inner)=expr{expr=inner;}") != 1
                or compact.count(".lookup_op(check,key.clone())") != 1
                or compact.count("self.assign_op(receiver,key,value)?.finish(self)?;") != 1
                or emitter.count("letcheck=ifmatches!(place,Place::Index(..)){") != 1
                or emitter.count("self.global(&names[i],&mutscratch)?.0") != 1
                or emitter.count("self.read(temp,check)?;") != 1):
            raise ValueError("review global declaration receiver selection and key width")
    if name == "global_start":
        compact = "".join(rust.split())
        if (compact.count("wide=env.save_field(true,name.as_bytes());") != 2
                or compact.count("push_pending(&mutself.debug_state.operands,depth,receiver);") != 1
                or compact.count("push_pending(&mutself.debug_state.operands,depth,bytes(name));") != 1
                or compact.count("letfirst=self.stage_operands(None,&mutvalues,mark);") != 1
                or compact.count("letlimit=first+names.len()+1+usize::from(captured&&wide);") != 1
                or compact.count("end=global_start(end,captured,wide).ok_or(") != 1
                or compact.count("lettemp=first+i+1;letcheck=env.globals(self);") != 1
                or compact.count("self.debug_state.operands[temp].1=found;") != 1
                or compact.count("letvalue=slots[first+i].1.clone();") != 1
                or compact.count("self.debug_state.operands.truncate(start);result?;") != 1):
            raise ValueError("review global destination slots and check temporaries")
    if name == "push_pending":
        compact = "".join(rust.split())
        if (compact.replace(",);", ");").count("push_pending(slots,depth,std::mem::replace(value,Value::Nil));") != 1
                or compact.replace(",);", ");").count("push_pending(&mutself.debug_state.operands,depth,written.borrow().clone());") != 1
                or compact.count("debug_assert_eq!(position,index);") != 1
                or compact.count("*self=Self::Staged(index);") != 1
                or compact.count("*operand=Operand::Staged(index);") != 1
                or compact.count("self.debug_state.operands.truncate(start);result}") != 1):
            raise ValueError("review pending assignments and nested operand cleanup")
    if name == "assignment_conflict":
        compiler = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
        key_prefix = """                let mark = self.roots.mark();
                let mut table = self.operand(env, base, true)?;
                let index = if let Operand::Saved(value) = &mut table
                    && Self::assignment_call(env, key)
                {
                    let start = self.stage_operands(Some(value), &mut [], mark);
                    let result = self.operand(env, key, false);
                    if result.is_err() {
                        self.capture_operands();
                    }
                    self.restore_operands(start, Some(value), &mut []);
                    result?
                } else {
                    self.operand(env, key, false)?
                };"""
        field_value = """    fn field_prefix<T>(
        env: &Env,
        target: &Expr,
        receiver: Option<T>,
        index: Option<T>,
    ) -> (Option<T>, Option<T>) {
        let (stored, key_first) = match target {
            Expr::Index(base, index) => {
                let index = index.fallthrough_operand();
                let stored = match index {
                    Expr::Bytes(s) => env.save_field(true, s),
                    _ => index.immediate_key().is_none(),
                };
                let captured =
                    matches!(base.as_ref(), Expr::Var(n) if env.locals.contains_key(n.as_str()));
                (stored, captured && !index.deferred_key())
            }
            Expr::Var(name) => (env.save_field(true, name.as_bytes()), false),
            _ => return (None, None),
        };
        let index = if stored { index } else { None };
        if key_first {
            (index, receiver)
        } else {
            (receiver, index)
        }
    }

    fn field_value(
        &mut self,
        env: &Env,
        target: &Expr,
        rhs: &Expr,
        table: &mut Operand,
        key: &mut Operand,
        mark: gc::Mark,
    ) -> Result<Value> {
        if !Self::assignment_call(env, rhs) {
            return self.one(env, rhs);
        }
        let receiver = match table {
            Operand::Saved(v) => Some(v),
            _ => None,
        };
        let index = match key {
            Operand::Saved(v) => Some(v),
            _ => None,
        };
        let (first, last) = Self::field_prefix(env, target, receiver, index);
        let tail = match last {
            Some(v) => std::slice::from_mut(v),
            None => &mut [],
        };
        if first.is_none() && tail.is_empty() {
            return self.one(env, rhs);
        }
        let values = self.nested_argument(env, rhs, first, tail, mark)?;
        Ok(values.into_iter().next().unwrap_or(Value::Nil))
    }

    // A redirected setter receives the final table, but the caller's
    // copied receiver is still the originally evaluated table.
    #[cold]
    fn setter_slots(
        env: &Env,
        target: &Expr,
        rhs: &Expr,
        receiver: Option<Value>,
        saved_key: bool,
        args: &[Value],
    ) -> Values {
        let index = saved_key.then(|| at(args, 1));
        let (first, last) = Self::field_prefix(env, target, receiver, index);
        let mut slots = Vec::with_capacity(3);
        slots.extend(first);
        slots.extend(last);
        if Self::source_temporary(env, rhs) {
            slots.push(at(args, 2));
        }
        slots
    }

    fn assignment(&mut self, env: &Env, targets: &[Expr], exprs: &[Expr]) -> Result<()> {
        // One store has no later assignment that could invalidate its
        // target. Evaluate the target first and adjust the RHS to one value.
        if let ([target], [rhs]) = (targets, exprs) {
            let mark = self.roots.mark();
            match self.target(env, target)? {
                Target::Local(slot) => {
                    // The live binding is rooted by this frame or its
                    // owner. A join in the RHS can release the old cell.
                    let value = self.one(env, rhs)?;
                    self.destination(env, target, &slot).replace(value);
                }
                Target::Field(mut base, mut key) => {
                    let value = self.field_value(env, target, rhs, &mut base, &mut key, mark)?;
                    let receiver = match &base {
                        Operand::Saved(v) => Some(v.clone()),
                        _ => None,
                    };
                    let saved_key = matches!(key, Operand::Saved(_));
                    let operation = self
                        .assign_op(base.read(self, env), key.read(self, env), value)
                        .map_err(|err| match target {
                            Expr::Index(base, _) => self.context(err, env, base),
                            _ => err,
                        })?;
                    if let meta::Operation::Call(_, args, _) = &operation {
                        let mut slots =
                            Self::setter_slots(env, target, rhs, receiver, saved_key, args);
                        let start = self.stage_operands(None, &mut slots, mark);
                        let result = operation.finish(self);
                        if result.is_err() {
                            self.capture_operands();
                        }
                        self.restore_operands(start, None, &mut slots);
                        result?;
                    }
                }
            }
            return Ok(());
        }"""
        deferred = """                    if key.deferred_key() {
                        let reg = *next;
                        self.register(reg)?;
                        *next += 1;
                        // Discharge variables before loading the table, but
                        // place a relocatable result in the following slot.
                        if matches!(key, Expr::Var(_)) {
                            let key = self.operand(key, next)?;
                            self.emit(Op::Getupval, reg, id, 0)?;
                            return Ok(Place::Index(reg, key));
                        }
                        self.emit(Op::Getupval, reg, id, 0)?;
                        return Ok(Place::Index(reg, self.operand(key, next)?));
                    }
                    let key = self.operand(key, next)?;
                    let reg = *next;
                    self.register(reg)?;
                    self.emit(Op::Getupval, reg, id, 0)?;
                    *next += 1;"""
        literal = """    pub(crate) fn deferred_key(&self) -> bool {
        matches!(
            self,
            Self::Nil
                | Self::Bool(_)
                | Self::Int(_)
                | Self::Float(_)
                | Self::Bytes(_)
                | Self::Var(_)
        ) || self.numeric_constant().is_some()
    }"""
        parser = (ROOT / "src/compiler.rs").read_text(encoding="utf8")
        if (rust.count(key_prefix) != 1 or rust.count(field_value) != 1
                or compiler.count(deferred) != 1 or parser.count(literal) != 1
                or rust.count("self.field_value(env, target, rhs, &mut base, &mut key, mark)?;") != 1):
            raise ValueError("review assignment operand order during key and value evaluation")
        protect = """    fn protect(&mut self, written: &Slot, upvalue: Option<&str>, index: usize) -> bool {
        if assignment_conflict(self, written, upvalue) {
            *self = Self::Staged(index);
            true
        } else {
            false
        }
    }

    fn read(self, vm: &Lua, env: &Env) -> Value {
        match self {
            Self::Captured(name, slot) => env.resolve(vm, &name, &slot).borrow().clone(),
            Self::Live(slot) => slot.borrow().clone(),
            Self::Saved(value) => value,
            Self::Staged(index) => vm.debug_state.operands[index].1.clone(),
        }
    }"""
        places = """        // The places and their absolute slot indices are scoped to
        // assign_many. Nested evaluations drain only their own suffix.
        let start = self.debug_state.operands.len();
        let result = self.assign_many(env, targets, exprs);
        if result.is_err() {
            self.capture_operands();
        }
        self.debug_state.operands.truncate(start);
        result
    }

    fn assign_many(&mut self, env: &Env, targets: &[Expr], exprs: &[Expr]) -> Result<()> {
        let mut places = Vec::with_capacity(targets.len());
        let depth = self.debug_state.stack.len();
        let mark = self.roots.mark();
        for expr in targets {
            let mut place = self.target(env, expr)?;
            if let Target::Field(base, key) = &mut place {
                let (first, last) = Self::field_prefix(env, expr, Some(base), Some(key));
                let slots = &mut self.debug_state.operands;
                for operand in first.into_iter().chain(last) {
                    if let Operand::Saved(value) = operand {
                        let index =
                            push_pending(slots, depth, std::mem::replace(value, Value::Nil));
                        *operand = Operand::Staged(index);
                    }
                }
                self.roots.restore(mark);
            }
            // Stores run right to left. For t[i], i = f(), g(), capture
            // the original i before evaluating either right-hand expression.
            if let (Target::Local(written), Expr::Var(name)) = (&place, expr)
                && !places.is_empty()
            {
                let upvalue = env.captured_slot(name, written).then_some(name.as_str());
                let written = env.resolve(self, name, written).clone();
                let index = self.debug_state.operands.len();
                let mut saved = false;
                for earlier in &mut places {
                    if let Target::Field(base, key) = earlier {
                        saved |= base.protect(&written, upvalue, index);
                        saved |= key.protect(&written, upvalue, index);
                    }
                }
                if saved {
                    // One MOVE or GETUPVAL protects every alias.
                    let position = push_pending(
                        &mut self.debug_state.operands,
                        depth,
                        written.borrow().clone(),
                    );
                    debug_assert_eq!(position, index);
                }
            }
            places.push(place);
        }"""
        if (rust.count(protect) != 1 or rust.count(places) != 1
                or rust.count("if assignment_conflict(self, written, upvalue) {") != 1
                or compiler.count("(Place::Local(r), Place::Index(table, key)) if r == table || r == key") != 1
                or compiler.count("(Place::Local(r), Place::Integer(table, key)) if r == table") != 1
                or compiler.count("(Place::Local(r), Place::Field(table, key)) if r == table") != 1
                or compiler.count("(Place::Upvalue(i), Place::Upfield(table, key)) if i == table") != 1):
            raise ValueError("review indexed assignment conflict handling")
    if name == "upvalue_replacement":
        access = """            "debug.getupvalue" | "debug.setupvalue" => {
                let replacement = if name == "debug.setupvalue" {
                    Some(
                        upvalue_replacement(args.len())
                            .ok_or_else(|| self.argument_error(name, 3, "value expected"))?,
                    )
                } else {
                    None
                };
                let Some(up) = self.debug_upvalue(name, args, 0)? else {
                    return Ok(vec![]);
                };
                if let Some(index) = replacement {
                    up.slot.replace(args[index].clone());
                    up.label
                } else {
                    return Ok(vec![up.label, up.slot.borrow().clone()]);
                }
            }"""
        if rust.count(access) != 1:
            raise ValueError("review upvalue lookup and topmost assignment")
    if name == "debug_integer":
        locals_rs = (ROOT / "src/locals.rs").read_text(encoding="utf8")
        chunks = (ROOT / "src/chunk.rs").read_text()
        bytevm = (ROOT / "src/bytevm.rs").read_text()
        symbols = (ROOT / "src/symbols.rs").read_text()
        active = """    pub(crate) fn active_locals(&self, pc: u32) -> impl Iterator<Item = &Local> {
        self.locals
            .iter()
            .take_while(move |v| v.start_pc <= pc)
            .filter(move |v| pc < v.end_pc)
    }"""
        if (chunks.count(active) != 1 or bytevm.count(".active_locals(pc)") != 2
                or symbols.count(".active_locals(pc as u32)") != 1
                or locals_rs.count(".active_locals(0)\n                        .nth(index)") != 1):
            raise ValueError("review declaration start cutoff and inactive local rank")
        register_name = """    pub(super) fn register_name<'a>(
        &'a self,
        functions: &'a super::DeferredMap<usize, super::Rc<super::bytevm::ByteFn>>,
        level: usize,
        index: usize,
    ) -> Option<&'a [u8]> {
        let site = self.sites.iter().rev().nth(level)?;
        if let Position::Byte(function, pc) = &site.position {
            return function
                .proto
                .debug
                .active_locals(*pc as u32)
                .nth(index)?
                .name
                .as_deref();
        }
        // A call hook temporarily replaces the bytecode position with
        // the entry line and exposes the incoming parameter transfer.
        let (base, count) = self.locals.iter().rev().nth(level)?.transfer;
        let offset = index.checked_sub(base.checked_sub(1)?)?;
        if offset > count {
            return None;
        }
        let Value::Function(id) = self.stack.iter().rev().nth(level)? else {
            return None;
        };
        let proto = &functions.get(id)?.proto;
        if offset == count && proto.flags & 3 == 0 {
            return None;
        }
        proto.debug.locals.get(offset)?.name.as_deref()
    }"""
        display = r"""        let label = if name.contains('\u{fffd}') {
            let text = name.clone();
            match state.register_name(&self.byte_functions, level, index) {
                Some(raw) if String::from_utf8_lossy(raw) == text.as_ref() => {
                    Value::bytes(raw.to_vec())
                }
                _ => bytes(&text),
            }
        } else {
            bytes(name)
        };
        Ok(match value {
            Some(value) => vec![label, value],
            None => vec![label],
        })"""
        if rust.count(register_name) != 1 or locals_rs.count(display) != 1:
            raise ValueError("review original register name and call parameter rank")
        bindings = """        let active = proto.debug.active_locals(pc as u32);
        for (local, slot) in active.zip(regs.iter()) {
            let label = local.name.as_deref().unwrap_or(b"(temporary)");
            bindings.push((
                Rc::from(String::from_utf8_lossy(label).as_ref()),
                slot.clone(),
            ));
        }
        let visible = limit.min(regs.len());
        if visible > bindings.len() {
            let label: Rc<str> = Rc::from("(temporary)");
            bindings.extend(
                regs[bindings.len()..visible]
                    .iter()
                    .map(|slot| (label.clone(), slot.clone())),
            );
        }"""
        address = """        frame.materialize();
        if n < 0 {
            let Some(extra) = &frame.extra else {
                return Ok(vec![Value::Nil]);
            };
            let mut values = extra.borrow_mut();
            let Some(slot) = values.get_mut((n.unsigned_abs() - 1) as usize) else {
                return Ok(vec![Value::Nil]);
            };
            return Ok(edit_local(bytes("(vararg)"), slot, replacement));
        }
        let Some((name, slot)) = frame.bindings.get(index) else {
            let mut live = frame.bindings.len();
            if n > 0 {
                for (depth, value) in &mut state.operands {
                    if Some(*depth) == state.stack.len().checked_sub(level) {
                        if index == live {
                            return Ok(edit_local(bytes("(temporary)"), value, replacement));
                        }
                        live += 1;
                    }
                }
            }
            if n > 0
                && let Some(window) = &mut state.hook_window
                && let Some(cell) = hook_cell(state.stack.len(), level, window.depth, live, index)
            {
                window.expand(&self.functions, live);
                let mut cells = window.cells.borrow_mut();
                if let Some(slot) = cells.get_mut(cell) {
                    return Ok(edit_local(bytes("(temporary)"), slot, replacement));
                }
            }
            if n > 0 && level > 0 {
                let native = match state.stack.iter().rev().nth(level) {
                    Some(Value::Native(_)) => true,
                    Some(Value::Function(id)) => self.callbacks.contains_key(id),
                    _ => false,
                };
                let label = if native {
                    "(C temporary)"
                } else {
                    "(temporary)"
                };
                if let Some(function) = state.stack.iter().rev().nth(level - 1)
                    && let Some(child) = state.locals.iter_mut().rev().nth(level - 1)
                    && let Some(values) = child.relocated(function, index, live, label, replacement)
                {
                    return Ok(values);
                }
            }
            return Ok(vec![Value::Nil]);
        };
        let value = if let Some(v) = replacement {
            slot.replace(v);"""
        if locals_rs.count(bindings) != 1 or locals_rs.count(address) != 1:
            raise ValueError("review debugger binding materialization and slot access")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        select_state = """        if id == self.current {
            current
        } else {
            self.debug.entry(id).or_default()
        }"""
        frame = """        let state = if let Some(thread) = thread {
            self.threads.debug_for(thread, &mut self.debug_state)
        } else {
            &mut self.debug_state
        };
        let Some(frame) = state.locals.iter_mut().rev().nth(level) else {
            return Err(self.argument_error(function, first, "level out of range"));
        };
        if frame.transfer.0 == 0
            && n > 0
            && frame.bindings.len() == index
            && matches!(
                (state.stack.iter().rev().nth(level), index),
                (Some(Value::Native("pcall")), 0) | (Some(Value::Native("xpcall")), 2)
            )
        {
            Rc::make_mut(&mut frame.bindings).push((
                Rc::from("(C temporary)"),
                Rc::new(RefCell::new(Value::Bool(true))),
            ));
        }
        frame.materialize();"""
        varargs = "self.extra = extra.filter(|_| function.proto.flags & 1 != 0).cloned();"
        if (coroutine.count(select_state) != 1 or locals_rs.count(frame) != 1
                or locals_rs.count(varargs) != 1):
            raise ValueError("review register frame and vararg visibility")
        narrowing = "(#[verifier::truncate] (n as i32)) as i64"
        if verus.count(narrowing) != 1:
            raise ValueError("review 32-bit debug argument truncation")
        verus = verus.replace(narrowing, "n as i32 as i64")
        checks = """        let early = if write { Some(number(0)?) } else { None };
        let n = number(1)?;
        let target = at(args, 0);
        let index = usize::try_from(n.wrapping_sub(1)).unwrap_or(usize::MAX);
        if !write {
            if let Value::Function(id) = target {"""
        depth = """        let level = match early {
            Some(level) => level,
            None => number(0)?,
        };
        let level = usize::try_from(level)
            .map_err(|_| self.argument_error(function, first, "level out of range"))?;
        // lua_getstack precedes luaL_checkany for the replacement.
        if write && args.len() < 3 {
            let depth = match thread {
                Some(id) if id != self.threads.current => {
                    self.threads.saved_debug(id).map_or(0, |s| s.locals.len())
                }
                _ => self.debug_state.locals.len(),
            };
            if level >= depth {
                return Err(self.argument_error(function, first, "level out of range"));
            }
            return Err(self.argument_error(function, first + 2, "value expected"));
        }
        let replacement = write.then(|| args[2].clone());"""
        if (locals_rs.count("self.debug_position(function, first + i, args.get(i))") != 1
                or rust.count("integer(value).map(debug_integer)") != 1
                or locals_rs.count(checks) != 1 or locals_rs.count(depth) != 1
                or locals_rs.count("let first = 1 + usize::from(thread.is_some());") != 1
                or rust.count("let offset = usize::from(thread.is_some());") != 1
                or rust.count("let f = match args.get(offset) {") != 1
                or rust.count(".debug_position(function, offset + 1, target)") != 1
                or rust.count("frame_index(state.stack.len(), level)") != 1
                or rust.count("self.debug_position(name, base + 2, args.get(base + 1))?") != 1
                or rust.count("self.debug_upvalue(name, args, 0)?") != 2
                or rust.count("let dest = self\n                    .debug_upvalue(name, args, 0)?") != 1
                or rust.count("let src = self\n                    .debug_upvalue(name, args, 2)?") != 1
                or rust.count('let write = name == "debug.setuservalue";') != 1
                or rust.count("let position = if write { 3 } else { 2 };") != 1
                or rust.count("let index = match args.get(position - 1) {") != 1
                or rust.count(".debug_position(name, position, arg)") != 1):
            raise ValueError("review debug-library index conversions")
    if name == "rebind_closers":
        clauses = """        while i != 0
            invariant
                i<=registers.len()==cells.len()==old(cells).len(),
                sorted(registers@),
                forall |j:int| 0<=j<registers.len() ==> #[trigger] registers@[j]<current.len(),
                forall |j:int| 0<=j<i ==> #[trigger] cells@[j]==old(cells)@[j],
                forall |j:int| i<=j<registers.len() ==> #[trigger] cells@[j]==current@[registers@[j] as int]
                    && registers@[j]>=base,
            decreases i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("rebind_closers loop annotations changed")
        verus = verus.replace(clauses, "        while i != 0 {")
        allocate = """fn slot(v: Value) -> Slot {
    Rc::new(RefCell::new(v))
}"""
        detach = """                Opcode::Close => {
                    for cell in Rc::make_mut(&mut r.regs)
                        .get_mut(a..)
                        .ok_or("invalid close register")?
                    {
                        let v = cell.borrow().clone();
                        *cell = slot(v);
                    }
                    // CLOSE detached the captured cells. Debugger writes
                    // now address the new register cells, as do later closes.
                    rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, a)
                        .ok_or("invalid close register")?;
                    r.closing = Some((a, None));
                    r.refresh(self);
                }"""
        if rust.count(allocate) != 1 or rust.count(detach) != 1:
            raise ValueError("review fresh CLOSE slot allocation and rebind ordering")
        for call in ("rebind_closers(&r.closers.registers, &mut r.closers.values, &r.regs, a)",
                     "self.closers.pop_from(0).map(|cell| cell.borrow().clone())",
                     "CloseAction::Call(cell) => {\n                    let value = cell.borrow().clone();",
                     "for cell in &self.closers.values {\n            vm.roots.slot(cell);"):
            if rust.count(call) != 1:
                raise ValueError("close cell selection or roots changed")
    if name == "commit_return":
        clauses = """        while i < values.len()
            invariant
                i<=values.len()==old(values).len(),
                start+values.len()==end<=regs.len(),
                forall |j:int| 0<=j<i ==> #[trigger] values@[j]==regs@[start+j],
            decreases values.len()-i,
        {"""
        read = """fn live_result(cell: &Slot) -> Value {
    cell.borrow().clone()
}"""
        if verus.count(clauses) != 1 or rust.count(read) != 1:
            raise ValueError("review live return loop annotations and slot read")
        if (rust.count("let start = Instruction(p.code[r.pc - 1]).a();") != 1 or
                rust.count("commit_return(start, &r.regs, &mut values)") != 1):
            raise ValueError("review final return start or live register bank")
        verus = verus.replace(clauses, "        while i < values.len() {")
    if name == "advance_close":
        for call in ("match advance_close(&mut r.closers, &mut r.closing)",
                     "type PendingClose = Option<(usize, Option<usize>)>;",
                     "let count = pending_count(a, end, r.regs.len(), r.spill.len())",
                     "r.closing = Some((0, Some(count)));",
                     "let mut values = vec![Value::Nil; count];",
                     ".frame(self.mark, &self.regs, self.direct_captures()),",
                     "for cell in self.regs.iter().chain(self.direct_captures()) {"):
            if rust.count(call) != 1:
                raise ValueError("pending return dispatch or roots changed")
        if "r.closing.take()" in rust:
            raise ValueError("pending return moved outside verified close transition")
    if name == "begin_close_error":
        for kind in ("struct CloseHandler", "enum CloseDecision"):
            pattern = rf"^{kind} \{{\n.*?^\}}$"
            actual = re.findall(pattern, rust, re.M | re.S)
            if len(actual) != 1 or actual != re.findall(pattern, verus, re.M | re.S):
                raise ValueError(f"close context changed for {kind}")
        context = """match begin_close_error(
            &mut self.close_handler,
            self.threads.current,
            self.native_depth,
            finalizing,
            self.exit_request.is_some(),
            self.threads.closing_self(),
        )"""
        if rust.count(context) != 1:
            raise ValueError("ordinary close handler context changed")
    if name == "record_close_success":
        signature = "fn record_close_success(active: &mut Option<CloseHandler>, transformed: bool)"
        rust = rust.replace(signature + " {", signature + " -> () {")
    if model == "fragments/registration" and name == "add":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        compiler = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
        logging = """Stmt::Label(_) => seen_label = true,
                _ if seen_label => {
                    let names = match stmt {
                        Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => names.as_slice(),
                        Stmt::LocalFunction(name, _) => std::slice::from_ref(name),
                        _ => &[],
                    };
                    for name in names {
                        let old = env.locals.get(name.as_str()).cloned();
                        bindings.push((pc, closers.len(), name, old));"""
        restore = """if target < pc {
                        let index = bindings.partition_point(|entry| entry.0 < target);
                        if let Some(&(_, depth, _, _)) = bindings.get(index) {
                            if depth < closers.len() {
                                let base = env
                                    .bindings
                                    .len()
                                    .checked_sub(bindings.len() - index)
                                    .ok_or("invalid goto binding depth")?;
                                self.leave_block(
                                    env,
                                    base,
                                    closers.split_off(depth),
                                    Ok(Flow::Continue),
                                )?;
                            }
                            for (_, _, name, old) in bindings.drain(index..).rev() {
                                Rc::make_mut(&mut env.bindings).pop();
                                if let Some(slot) = old {
                                    env.locals.insert(Rc::from(name.as_str()), slot);
                                } else {
                                    env.locals.remove(name.as_str());"""
        levels = """Stmt::Local(names, _) | Stmt::CloseLocal(names, _, _) => level += names.len(),
                Stmt::LocalFunction(_, _) => level += 1,
                Stmt::Label(name) => {
                    let level = if last.is_some_and(|end| index < end) {
                        level"""
        jump = """let level = self.labels[scope][name].level;
        if level > self.top {
            return Err("goto enters a local scope".into());
        }
        if level < self.top {
            self.emit(Op::Close, level, 0, 0)?;"""
        lexical_close = """        if matches!(result, Ok(Flow::Continue | Flow::Break | Flow::Goto(_))) {
            locals::detach_scope(env, base, &mut closers);
        }
        let returning = match &result {
            Ok(Flow::Returning(view)) => Some(view.frame(env)),
            _ => None,
        };
        let env = returning.as_ref().unwrap_or(env);
        let owner = env.active_owner(self);
        self.roots.env(env, owner);
        if let Some(locals) = self.debug_state.locals.last_mut() {
            locals.source(env);
        }
        self.close_targets(closers, result)"""
        if vm.count(logging) != 1 or vm.count(restore) != 1 or vm.count(lexical_close) != 1:
            raise ValueError("review backward goto binding log and close depth")
        if compiler.count(levels) != 1 or compiler.count(jump) != 1:
            raise ValueError("review nonterminal label level and CLOSE emission")
    if model == "fragments/registration":
        if name == "truth":
            rust = rust.replace("pub fn truth(", "fn truth(")
        else:
            methods = re.findall(rf"^    fn {name}\(.*?^    \}}$", rust, re.M | re.S)
            if len(methods) != 1:
                raise ValueError(f"expected one close registration method {name}")
            rust = dedent(methods[0])
            # Verus tracks the failure variant. Guard both original
            # diagnostics before projecting their formatted string.
            diagnostic, reason = {
                "needs_close": ("""format!("variable '{name}' got a non-closable value")""", "NotClosable"),
                "add": ('"out of order to-be-closed register".into()', "Order"),
            }[name]
            if rust.count(diagnostic) != 1:
                raise ValueError(f"review close registration diagnostic in {name}")
            rust = rust.replace(diagnostic, "Reason::" + reason)
    if name == "close_arguments":
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        select_base = """    fn take_base_closers(&mut self) -> Values {
        let id = self.threads.current;
        let Some(markers) = self.peer.as_mut().and_then(|peer| peer.closing.remove(&id)) else {
            return vec![];
        };
        if markers.is_empty() {
            return vec![];
        }
        let prefix = self.threads.peer_prefix.get(&id);
        let slots = prefix.or_else(|| self.threads.test_slots.get(&id));
        let base: Values = markers
            .into_iter()
            .filter_map(|index| slots?.get(index.checked_sub(1)?).cloned())
            .collect();
        self.roots.values(&base);
        if prefix.is_none() {
            self.threads.test_slots.remove(&id);
        }
        base
    }"""
        finish_close = """    fn finish_close(&mut self, mut stack: Stack, mut outcome: Result<()>) -> Result<()> {
        self.detach_failed_region(&mut stack, 0);
        self.threads.self_close = None;
        // Release interrupted call records before any close method
        // enters C. Stack capacity changes only after cleanup.
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        self.host_reset_frames()?;
        #[cfg(feature = "c-host")]
        let base = self.take_base_closers();
        // Reset discards the suspended call chain before running any
        // cleanup. The activated stack still roots the resources.
        while !self.debug_state.stack.is_empty() {
            self.debug_state.pop();
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut markers = std::mem::take(&mut self.debug_state.require_closers);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let boundary = self
            .debug_state
            .require_close_depth
            .take()
            .unwrap_or(stack.len());
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        for marker in &markers {
            self.roots.slot(marker);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let initial_prefix = markers.len();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Some((_, count)) = self.debug_state.require_bridge.take() {
            // The nested Lua scope sits above the C caller's own slots.
            let inner = markers.drain(..count).rev().collect();
            outcome = self.unwind(inner, outcome);
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut callers = std::mem::take(&mut self.debug_state.loader_callers)
            .into_iter()
            .peekable();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        let mut api_index = 0;
        // Visit every boundary, including zero after the last pop.
        // A pending require buffer may need closing on an empty stack.
        for _ in 0..=stack.len() {
            #[cfg(all(feature = "c-host", target_os = "linux"))]
            if !markers.is_empty() && stack.len() == boundary {
                // Capture encounters nested buffers innermost first,
                // while unwind consumes its input from the opposite end.
                markers.reverse();
                outcome = self.unwind(std::mem::take(&mut markers), outcome);
            }
            let Some(activation) = stack.pop() else {
                break;
            };
            if let Activation::Api(frame) = activation {
                #[cfg(all(feature = "c-host", target_os = "linux"))]
                if frame.direct {
                    if callers.peek().is_some_and(|row| row.api_index == api_index) {
                        let prefix = callers.next().unwrap().close_prefix;
                        let already_closed = initial_prefix - markers.len();
                        let count = prefix.saturating_sub(already_closed).min(markers.len());
                        if count > 0 {
                            outcome = self.unwind(markers.drain(..count).rev().collect(), outcome);
                        }
                    }
                    api_index += 1;
                }
                outcome = frame.close(self, outcome);
            } else if let Activation::Lua(frame) = activation {
                outcome = frame.close(self, outcome);
                if self.threads.closing_self() {
                    self.threads.self_close = None;
                    self.pending_error = None;
                    outcome = Ok(());
                }
            }
        }
        #[cfg(feature = "c-host")]
        if !base.is_empty() {
            outcome = self.unwind(base, outcome);
        }
        outcome
    }"""
        require_box = """            if frame.promoted {
                // A failed unprotected search retains the promoted box in
                // its live C slot. A later debug.setlocal redirects __close.
                if result.is_err()
                    && self.debug_state.require_base.is_some()
                    && self.debug_state.retry_depth == Some(self.native_depth)
                    && self.debug_state.failed.is_some()
                    && !self.threads.closing_self()
                    && self.threads.peer_failure.as_ref().is_some_and(|failure| {
                        failure.id == self.threads.current
                            && (failure.deferred.is_empty() || failure.require_peer)
                    })
                {
                    self.debug_state.require_closers.push(frame.marker);
                    return result;
                }
                return self.unwind(vec![frame.marker], result);
            }"""
        if (ROOT / "src/package.rs").read_text(encoding="utf8").count(require_box) != 1:
            raise ValueError("review deferred require buffer ownership")
        if coroutine.count(select_base) != 1 or coroutine.count(finish_close) != 1:
            raise ValueError("review base marker selection and activation close order")
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        suspended = """        let (mut stack, outcome) = match self.threads.states.insert(id, State::Active) {
            Some(State::Suspended(stack)) => (stack, Ok(())),"""
        reset = "let outcome = self.finish_close(stack, outcome);"
        frame_close = "let result = vm.unwind(self.closers.values, outcome);"
        if (coroutine.count(suspended) != 1 or coroutine.count(reset) != 1
                or coroutine.index(suspended) >= coroutine.index(reset) or bytevm.count(frame_close) != 1):
            raise ValueError("review suspended reset and remaining frame registrations")
        ordinary = """        let object = error.filter(|_| !clean_exit).map(|msg| {
            let object = pending.cloned().unwrap_or_else(|| bytes(msg));
            Self::protected_error(object)
        });
        let args = close_arguments(value, object);"""
        transfer = """            let result = self.call_closer(
                value,
                clean_exit,
                outcome.as_ref().err().map(String::as_str),
                pending.as_ref(),
            );"""
        shutdown = """                if !request.close || self.threads.current != 0 {
                    break;
                }
                shutdown = self.exit_request.take();
                clean_exit = self.pending_error.is_none();"""
        fallback = """                    if shutdown.is_some()
                        && self.exit_request.is_none()
                        && self.pending_error.is_none()
                    {
                        self.pending_error = Some(bytes(&msg));
                    }
                    clean_exit = false;
                    outcome = Err(msg);"""
        reverse = """        let mut remaining = closers.into_iter();
        let mut detached = false;
        while let Some(target) = remaining.next_back() {"""
        carry = """                Ok(_) => {
                    self.pending_error = pending;
                    record_close_success(&mut self.close_handler, transformed);
                }"""
        if (rust.count(reverse) != 1 or rust.count(carry) != 1
                or rust.count(ordinary) != 1 or rust.count(transfer) != 1
                or rust.count(shutdown) != 1 or rust.count(fallback) != 1
                or bytevm.count("super::close_arguments(value, None)") != 1):
            raise ValueError("review normal and protected close argument arity")
    if name == "close_metamethod":
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
        if (coroutine.count('let method = self.metamethod(&value, "__close");') != 1
                # linked_bootstrap also checks the entire method and excludes
                # __close from the initial string metatable's event set.
                or meta.count('let mt = self.raw_metatable(v)?;') != 1
                or meta.count('self.tables[mt].get_name(field.as_bytes())') != 1):
            raise ValueError("review protected close raw metatable lookup")
    if name == "error_argument":
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        direct = """        if matches!(ins.opcode(), Ok(Opcode::Call | Opcode::Tailcall))
            && let Some(arg) =
                error_argument(&self.suspension.waiting, ins.a(), ins.b(), self.regs.len())
            && matches!(*self.regs[arg - 1].borrow(), Value::Native("error"))
        {
            self.regs[arg].replace(Value::Nil);
        }"""
        raised = """                        if result.is_err()
                            && matches!(target, Value::Native("error"))
                            && self.pending_error.is_some()
                            && let Some(Activation::Lua(frame)) = stack.last()
                        {
                            frame.release_error_argument();
                        }"""
        if rust.count(direct) != 1 or coroutine.count(raised) != 1:
            raise ValueError("review failed error argument transfer")
    if name == "normal_close_depth":
        clauses = """        while i != 0
            invariant
                count+i<=stack.len(),
                count+depth(stack@,i as nat)==depth(stack@,stack@.len()),
            decreases i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("normal_close_depth loop annotations changed")
        verus = verus.replace(clauses, "        while i != 0 {")
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        for source, text in (
            (bytevm, "fn normal_close(&self) -> bool {\n        self.closing.is_some()"),
            (bytevm, "self.failed_normal_close(message);"),
            (vm, "if outcome.is_ok() && shutdown.is_none() {\n                        self.failed_normal_close(&msg);"),
            (vm, "let transformed = self.transform_close_error(message, true);\n        record_close_success(&mut self.close_handler, transformed);"),
            (vm, """self.with_dispatch_depth(|vm| {
                    vm.native_depth += usize::from(normal);
                    vm.pending_error = Some(vm.retry_handler(function, slot, message));
                });"""),
        ):
            if source.count(text) != 1:
                raise ValueError("review native close depth or transformation timing")
    if name == "charged_depth":
        clauses = """        while i != 0
            invariant
                count+i<=stack.len(),
                count+charges(stack@,i as nat)==charges(stack@,stack@.len()),
            decreases i,
        {"""
        bracket = """        let outer = self.native_depth;
        self.native_depth += charged_depth(stack);
        let result = self.resume_protected(stack, action, outer, false);
        self.native_depth = outer;
        result"""
        replay = """        let native_floor = self.native_depth;
        let mut outcome =
            start.and_then(|()| self.resume_protected(&mut stack, action, native_floor, true));"""
        resume_frame = """        let outer_depth = self.native_depth;
        self.native_depth += 1;"""
        handler = """                let outer = self.native_depth;
                if !coroutine_resume {
                    self.native_depth += normal_close_depth(stack);
                }
                self.pending_error = Some(if synchronous_library {
                    self.with_dispatch_depth(|vm| vm.retry_handler(handler, slot, &message))
                } else {
                    self.retry_handler(handler, slot, &message)
                });
                self.native_depth = outer;"""
        recover = """            if coroutine_resume {
                self.native_depth = native_floor;
                for entry in stack.iter_mut() {
                    if let Activation::Pairs(row) = entry {
                        row.1 = false;
                    }
                }
            }"""
        closer = """                    if coroutine_resume {
                        self.native_depth += 1;
                    }
                    action = suspend_closer(stack, method, value, error, message);"""
        if (any(rust.count(piece) != 1 for piece in (handler, recover, closer))
                or not rust.index(handler) < rust.index(recover) < rust.index(closer)):
            raise ValueError("review message handler and coroutine recovery depth")
        exit_states = (
            "let (state, result) = match outcome {",
            "(State::Suspended(stack), Ok(values))",
            "(State::Dead, Ok(values))",
            "(State::Failed(stack, error.clone(), kind), Err(error))",
        )
        restore = "self.native_depth = outer_depth;"
        if (any(rust.count(piece) != 1 for piece in (*exit_states, restore))
                or not all(rust.index(restore) < rust.index(piece) for piece in exit_states)):
            raise ValueError("review resume restoration before dispatch state publication")
        if (verus.count(clauses) != 1 or rust.count(bracket) != 1
                or rust.count(replay) != 1 or rust.count(resume_frame) != 1
                or rust.count("self.native_depth = outer_depth;") != 1
                or rust.index(resume_frame) >= rust.index(replay)
                or rust.index(replay) >= rust.index("self.native_depth = outer_depth;")):
            raise ValueError("review native protection accounting and depth restoration")
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        client = (ROOT / "c-host/client.c").read_text(encoding="utf8")
        test_api = (ROOT / "src/test_api.rs").read_text(encoding="utf8")
        park = """        let (callee, continuation) = self
            .threads
            .api_request
            .take()
            .ok_or("missing API continuation")?;
        continuation.activate(&mut self.roots);
        stack.push(Activation::Api(continuation));
        #[cfg(feature = "c-host")]
        if !self.threads.peer_callee.is_empty() {
            let mut callee = std::mem::take(&mut self.threads.peer_callee);
            self.activate_stack(&mut callee);
            stack.append(&mut callee);
        }
        Ok(match callee {
            Some(f) => Ok(ByteExit::TailCall(f, args)),
            None => Err(Stop::Yield(args)),
        })"""
        nested_yield = """        let original = self.debug_state.stack.len();
        let handler = match handler_slot {
            Some(cell) => Some(ProtectedHandler::Slot(cell)),
            None => handler.map(ProtectedHandler::Value),
        };
        let mut frames = vec![Activation::Protected(handler, Some(original))];
        let depth = self.threads.yield_depth.replace(self.depth + 1);
        let result = self.run_protected_stack(&mut frames, ByteExit::TailCall(target, args));
        self.threads.yield_depth = depth;
        match result {
            Ok(Stop::Yield(values)) => {
                // The temporary boundary only services the original
                // synchronous request. After a yield, only pcallk catches.
                if !protected {
                    frames[0] = Activation::Call(original);
                }
                self.threads.peer_callee = frames;
                Ok((true, values))
            }"""
        peer_request = """        let ((paused, mut values), prefix) = result?;
        if paused {
            let slots = std::mem::replace(s, ApiStack::new(&[], vec![])?);
            let frame = super::test_api::ApiContinuation::peer_call(
                self,
                slots,
                prefix,
                std::mem::take(closing),
                handle,
                results,
                protected,
            );
            self.threads.api_request = Some((None, Box::new(frame)));
            self.debug_state.native_yield = true;
            return Ok((1, values));
        }"""
        peer_recovery = """                self.threads.peer_recovered = true;
                self.native_depth = self.threads.peer_resume_depth;"""
        close_return = """                    Some(Activation::Closing(..)) => {
                        let message = resume_closer(stack, &mut self.pending_error, resumed_error)
                            .ok_or("missing close continuation")?;
                        return Err(message);
                    }"""
        protect = """                    stack.push(Activation::Protected(
                        handler.map(ProtectedHandler::Value),
                        None,
                    ));
                    if let Some(error) = overflow {
                        // Recovery runs the installed handler. When the
                        // call is yieldable it also restores the resumer's
                        // depth before continuing the coroutine.
                        return Err(error.into());
                    }
                    action = ByteExit::TailCall(target, args.collect());"""
        protect_admission = """                    let overflow =
                        super::protected_native_error(self.native_depth, self.sync_dispatches);
                    if let Some(error) = overflow
                        && forward_protected_overflow(
                            stack.len() == limit,
                            handler.is_some(),
                            self.threads.yield_depth == Some(self.depth + 1),
                        )
                    {
                        stack.push(Activation::Forward);
                        action = ByteExit::Return(vec![Value::Bool(false), bytes(error)]);
                        continue;
                    }"""
        charge_protect = """                    self.native_depth += 1;
                    if let Some(f) = &handler {
                        self.roots.value(f);
                    }"""
        full_protect = """                    if stack.len() == limit {
                        let message = if recovering {
                            "error in error handling"
                        } else {
                            STACK_OVERFLOW
                        };
                        let error = match handler {
                            Some(handler) => self.with_overflow_stack(stack, |vm| {
                                vm.apply_handler(handler, message)
                            }),
                            None => bytes(message),
                        };
                        self.native_depth -= 1;
                        let mut values = vec![Value::Bool(false), error];
                        let traced_return = traced.last() == Some(&stack.len());
                        if self.threads.yield_depth == Some(self.depth + 1) || traced_return {
                            self.transfer_hook("return", &mut values)?;
                            self.debug_state.pop();
                            if traced_return {
                                traced.pop();
                            }
                        }
                        action = ByteExit::Return(values);
                        continue;
                    }"""
        caught_protect = """            if base.is_some() {
                stack.pop();
            } else {
                stack[index] = Activation::Forward;
            }
            if self.native_depth > native_floor && charged_boundary(index, base) {
                self.native_depth -= 1;
            }"""
        admission_steps = (
            protect_admission, charge_protect, full_protect, protect, handler, recover, caught_protect,
        )
        if (any(rust.count(step) != 1 for step in admission_steps)
                or [rust.index(step) for step in admission_steps]
                != sorted(rust.index(step) for step in admission_steps)):
            raise ValueError("review Lua protection as a native depth owner")
        if (any(rust.count(piece) != 1 for piece in (park, nested_yield, close_return))
                or rust.count("self.threads.peer_callee = ") != 1
                or rust.count("Err(stop) => return Ok(stop),") != 2
                or rust.count("if std::mem::take(&mut self.debug_state.native_yield) {") != 2
                or host.count(peer_request) != 1 or host.count(peer_recovery) != 1
                or host.count("vm.host_nested_call(target, args, handler, handler_slot, protected)?") != 1
                or client.count("if(status==LUA_YIELD) longjmp(*L->handler,3);") != 1
                or test_api.count("self.threads.api_request = Some((Some(method), Box::new(next)));") != 1
                or test_api.count("self.threads.api_request = Some((\n                        target,") != 1):
            raise ValueError("review dispatch charge parking and continuation ownership")
        verus = verus.replace(clauses, "        while i != 0 {")
        handler_storage = """enum ProtectedHandler {
    Value(Value),
    #[cfg(feature = "c-host")]
    Slot(super::Slot),
}

impl ProtectedHandler {
    fn trace(&self, mut visit: impl FnMut(&Value)) {
        match self {
            Self::Value(value) => visit(value),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => visit(&cell.borrow()),
        }
    }

    fn resolve(&self) -> (Value, Option<super::Slot>) {
        match self {
            Self::Value(value) => (value.clone(), None),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => (cell.borrow().clone(), Some(cell.clone())),
        }
    }

    fn activate(&self, roots: &mut super::gc::Roots) {
        match self {
            Self::Value(value) => roots.value(value),
            #[cfg(feature = "c-host")]
            Self::Slot(cell) => roots.slot(cell),
        }
    }
}"""
        handler_recovery = """                let (handler, slot) = handler.resolve();
                let slot = slot.or_else(|| {
                    if base.is_none()
                        && (synchronous_library || self.threads.yield_depth == Some(self.depth + 1))
                    {
                        self.debug_state.handler_slot()
                    } else {
                        None
                    }
                });"""
        handler_direct = """                                let active = handler.as_ref().map(|handler| {
                                    let (value, slot) = handler.resolve();
                                    let mut active = self.active_handler(value, lua);
                                    if slot.is_some() {
                                        active.slot = slot;
                                    }
                                    active
                                });"""
        handler_activate = """                Activation::Closing(handler, _) => self.roots.value(handler),
                Activation::Protected(Some(handler), _) => handler.activate(&mut self.roots),"""
        handler_wire = """                    let (handle_bytes, handler_bytes) =
                        data.split_at_checked(8).ok_or("invalid continuation")?;
                    let handle = i64::from_le_bytes(
                        handle_bytes
                            .try_into()
                            .map_err(|_| "invalid continuation")?,
                    );
                    let errslot = if handler_bytes.is_empty() {
                        0
                    } else {
                        i64::from_le_bytes(
                            handler_bytes
                                .try_into()
                                .map_err(|_| "invalid handler index")?,
                        )
                    };"""
        handler_client = """    int64_t boundary[]={handle,errslot};
    int status=(int)request(L,op,nargs,results,(const char *)boundary,
                            errslot ? sizeof(boundary) : sizeof(handle));"""
        handler_fallback = """                    let handler = data.get(8..).unwrap_or_default().to_vec();
                    self.on_host_thread(id, |vm| vm.host_step(stack, "pcall", a, b, handler, close))
                }"""
        if (any(rust.count(piece) != 1 for piece in
                (handler_storage, handler_recovery, handler_direct, handler_activate))
                or host.count(handler_wire) != 1 or host.count(handler_fallback) != 1
                or client.count(handler_client) != 1):
            raise ValueError("review yieldable C handler identity and continuation packet")
    if name == "recovery_handler":
        # The existing scalar unwind proof projects a live handler token.
        rust = rust.replace("Option<&ProtectedHandler>", "Option<Value>")
        rust = rust.replace("Activation::Protected(handler, _) => handler.as_ref(),",
                            "Activation::Protected(handler, _) => handler.clone(),")
    if name == "protected_boundary":
        charged = """// A fresh host request starts at index zero. Once parked behind an
// API record it has left the native stack, even when it still catches.
fn charged_boundary(index: usize, base: Option<usize>) -> bool {
    index == 0 || base.is_none()
}"""
        run_stack = """            let mut message = match self.run_stack(
                stack,
                action,
                &mut resumed_error,
                native_floor,
                traced,
                synchronous_library,
            ) {"""
        enter_dispatch = """                    if call_name.is_some() {
                        if super::native_call_full(self.native_depth, self.sync_dispatches) {
                            if let Some((f, pc)) = frame.last_instruction() {
                                self.debug_state.byte_line(f, pc);
                            }
                            let mut site = self.error_location(0);
                            if site.is_none()
                                && frame
                                    .last_instruction()
                                    .is_some_and(|(f, _)| f.proto.source.is_none())
                            {
                                site = Some(b"?:?: ".to_vec());
                            }
                            return Err(self.operand_error(site, "C stack overflow".into(), None));
                        }
                        self.native_depth += 1;
                        frame.native_dispatch = true;
                    }
                    name = call_name;"""
        leave_dispatch = """                        if std::mem::take(&mut frame.native_dispatch)
                            && self.native_depth > native_floor
                        {
                            self.native_depth -= 1;
                        }
                        frame.accept(values)?;"""
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        sync_unwind = """                for entry in &mut stack[index + 1..] {
                    if let Activation::Substitution(frame) = entry
                        && std::mem::take(&mut frame.charged)
                    {
                        self.sync_dispatches -= 1;
                    }
                    let charged = match entry {
                        Activation::Lua(frame) => std::mem::take(&mut frame.native_dispatch),
                        Activation::Pairs(row) => std::mem::take(&mut row.1),
                        _ => false,
                    };
                    if charged && self.native_depth > native_floor {
                        self.native_depth -= 1;
                    }
                }
            }"""
        error_close = """        let dispatches = error.map(|_| std::mem::take(&mut self.sync_dispatches));
        let result = self.call_named(method, args, name);
        if let Some(saved) = dispatches {
            self.sync_dispatches = saved;
        }"""
        folded_dispatch = """    fn with_dispatch_depth<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let dispatches = std::mem::take(&mut self.sync_dispatches);
        let outer = self.native_depth;
        self.native_depth += dispatches;
        let result = run(self);
        self.native_depth = outer;
        self.sync_dispatches = dispatches;
        result
    }

    fn native_protected(
        &mut self,
        name: &str,
        args: Values,
        caller: Option<&gc::Mark>,
        handler_slot: Option<Slot>,
    ) -> Result<Values> {
        self.with_dispatch_depth(|vm| vm.protected_entry(name, args, caller, handler_slot))
    }"""
        direct_dispatch = """        let Some((event, kind @ ("metamethod" | "for iterator"))) = name else {
            return self.invoke_scoped_with_transfer(
                f,
                args,
                name.map(|(n, k)| (n.as_bytes(), k)),
                false,
                transfer,
            );
        };
        if native_call_full(self.native_depth, self.sync_dispatches) {
            let site = self.error_location(0);
            return Err(self.operand_error(site, "C stack overflow".into(), None));
        }
        self.sync_dispatches += 1;
        let result = self.invoke_scoped_with_transfer(
            f,
            args,
            Some((event.as_bytes(), kind)),
            false,
            transfer,
        );
        self.sync_dispatches -= 1;
        if event != "close"
            && event != "__gc"
            && let Err(message) = &result
        {
            self.failed_normal_close(message);
        }
        result
    }"""
        deep_dispatch = """        // run_protected_stack has restored its caller's native depth.
        // Reconstruct only the still active named calls for the handler,
        // after recording the failing frames and before running closers.
        let dispatches = self.sync_dispatches;
        self.sync_dispatches += stack
            .iter()
            .filter(|entry| match entry {
                Activation::Lua(frame) => frame.native_dispatch,
                Activation::Pairs(row) => row.1,
                _ => false,
            })
            .count();
        if let Err(message) = &result
            && message == STACK_OVERFLOW
            && self.pending_error.is_none()
            && self.close_handler.is_some()
        {
            // The handler runs before unwinding the live source callers.
            // Insert the captured heap segment above their debug slots.
            let top = self.debug_state.stack.len();
            let previous = self.debug_state.failed_at.replace(top);
            let handled = self.with_overflow_stack(&stack, |vm| vm.prepare_close_error(message));
            self.debug_state.failed_at = previous;
            if handled && let Some(handler) = &mut self.close_handler {
                handler.transformed = true;
            }
        } else if self.sync_dispatches != dispatches
            && let Err(message) = &result
        {
            let transformed = self.prepare_close_error(message);
            super::record_close_success(&mut self.close_handler, transformed);
        }
        self.sync_dispatches = dispatches;
        stack
            .into_iter()
            .rev()
            .fold(result, |outcome, activation| match activation {
                Activation::Lua(frame) => frame.close(self, outcome),"""
        if (any(vm.count(piece) != 1 for piece in (direct_dispatch, folded_dispatch, error_close))
                or rust.count(sync_unwind) != 1 or rust.count(deep_dispatch) != 1
                or rust.count("self.with_dispatch_depth(|vm| vm.resume_with_depth(id, args, remote_main))") != 1
                or rust.count("super::native_call_full(self.native_depth, self.sync_dispatches)") != 3):
            raise ValueError("review synchronous dispatch admission, transfer and failure cleanup")
        if (any(rust.count(piece) != 1 for piece in (enter_dispatch, leave_dispatch))
                or vm.count("const NATIVE_LIMIT: usize = 200;") != 1
                or bytevm.count("native_dispatch: false,") != 1
                or bytevm.count('Step::Call(f, args, Some((event, "metamethod")))') != 1
                or bytevm.count('Some(("close", "metamethod")),') != 1
                or bytevm.count('Some(("for iterator", "for iterator")),') != 1
                or bytevm.count("Step::Call(callee, argv, None)") != 2):
            raise ValueError("review named native dispatch entry and repayment")
        if (rust.count(charged) != 1 or rust.count("charged_boundary(") != 4
                or rust.count("if self.native_depth > native_floor\n"
                              "                                    && charged_boundary(stack.len(), base)\n"
                              "                                {\n                                    self.native_depth -= 1;") != 1
                or rust.count("if self.native_depth > native_floor && charged_boundary(index, base) {\n"
                              "                self.native_depth -= 1;") != 1
                or rust.count(run_stack) != 1
                or rust.count("if charged_boundary(i, *base)") != 1):
            raise ValueError("review active versus suspended protection charges")
        clauses = """        while i != 0
            invariant
                i<=stack.len(),
                boundary(stack@,i as nat)==boundary(stack@,stack@.len()),
            decreases i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("protected boundary annotations changed")
        verus = verus.replace(clauses, "        while i != 0 {")
        for call in ("protected_boundary(stack) else {",
                     "recovery_handler(&stack[index], resumed_error)",
                     "suspend_closer(stack, method, value, error, message)",
                     "resume_closer(stack, &mut self.pending_error, resumed_error)",
                     "self.host_allocation_error(e)"):
            if call not in rust:
                raise ValueError("protected unwind inputs changed")
    if name == "upvalue_slot":
        clauses = """        while i < captured.len()
            invariant
                captured@ == old(captured)@,
                i <= captured.len(),
                forall |j:int| 0<=j<i ==> captured@[j]@!=name@,
            decreases captured.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("upvalue_slot annotations changed")
        verus = verus.replace(clauses, "        while i < captured.len() {")
    if name == "captures_stack":
        clauses = """        while i < slots.len()
            invariant
                i <= slots.len(),
                forall |j:int| 0<=j<i ==> !slots@[j].in_stack,
            decreases slots.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("captures_stack annotations changed")
        verus = verus.replace(clauses, "        while i < slots.len() {")
    if name == "return_rewrite_allowed":
        clauses = """        while i < children.len()
            invariant
                i <= children.len(),
                forall |j:int| 0<=j<i ==> uncaptured(children@[j].upvalues@),
            decreases children.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("return_rewrite_allowed annotations changed")
        verus = verus.replace(clauses, "        while i < children.len() {")
    if name == "specialize_code":
        clauses = """        while i < code.len()
            invariant
                eligible(flags,children@,old(code)@),
                i <= code.len() == old(code).len(),
                forall |j:int| 0<=j<i ==> tag(#[trigger] old(code)@[j])<=84,
                forall |j:int| 0<=j<i ==> rewritten(old(code)@[j],#[trigger] code@[j]),
                forall |j:int| i<=j<code.len() ==> #[trigger] code@[j]==old(code)@[j],
            decreases code.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("specialize_code annotations changed")
        verus = verus.replace(clauses, "        while i < code.len() {")
    if name == "has_closer":
        clauses = """        while i < code.len()
            invariant
                i <= code.len(),
                forall |j:int| 0<=j<i ==> !closer(#[trigger] code@[j]),
            decreases code.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("has_closer annotations changed")
        verus = verus.replace(clauses, "        while i < code.len() {")
    if name == "capture_start":
        clauses = """        while n > 0 && index < scopes[n - 1].base
            invariant
                n <= scopes.len(),
                forall|i:int| n <= i < scopes.len() ==> index < scopes@[i].base,
            decreases n,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("capture_start annotations changed")
        verus = verus.replace(clauses, "        while n > 0 && index < scopes[n - 1].base {")
    if name == "frame_index":
        if (rust.count("let Some(index) = frame_index(state.stack.len(), level) else {") != 1
                or rust.count("let f = &state.stack[index];") != 1):
            raise ValueError("review lua_getinfo level selection")
    if name == "exposed_local":
        access = """        "dbgetlocal" | "dbsetlocal" => {
            let write = op == "dbsetlocal";
            let target = if a == 0 {
                s.get(-1)
            } else {
                Int(level(vm, thread, a)?)
            };
            if a == 0 && !matches!(target, Function(_)) {
                return Ok((0, out));
            }
            let failed = if target == Int(0) && b > 0 {
                vm.threads
                    .failed_lua(thread)
                    .map(|frame| frame.host_local((b - 1) as usize).0)
            } else {
                None
            };
            if (thread == vm.threads.current
                || vm.threads.visible_yield_slots(thread)
                || failed.is_some())
                && target == Int(0)
                && s.status != "HOOK"
            {
                // Exposed top frames read and write the actual API stack.
                let Some(index) = exposed_local(s.values.len(), b) else {
                    return Ok((0, out));
                };
                if write {
                    let replacement = s.pop()?;
                    if index < s.values.len() {
                        s.values[index] = replacement;
                    }
                } else {
                    s.values.push(s.values[index].clone());
                }
                return Ok((1, failed.unwrap_or_else(|| b"(C temporary)".to_vec())));
            }
"""
        if rust.count(access) != 1:
            raise ValueError("review temporary slot access and consuming writes")
    if name == "frame_level":
        blocks = re.findall(r"^// BEGIN HookSlots\n(.*?)^// END HookSlots$", verus, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError("expected one host hook slot projection")
        excerpt = "\n".join(line[2:].removeprefix(" ") for line in blocks[0].splitlines())
        peer = (ROOT / "src/host_api.rs").read_text()
        capture = "let mut hook = host_debug::HookSlots::capture(self, s);"
        sync = "if let Some(hook) = &mut hook {\n                hook.sync(s);"
        if (rust.count(excerpt) != 1 or peer.count(capture) != 1 or peer.count(sync) != 1
                or peer.index(capture) >= peer.index(sync)):
            raise ValueError("review C hook slots and API writeback")
        if (rust.count("let level = frame_level(depth(vm, thread), id).ok_or(") != 1
                or rust.count("let Some(index) = super::super::debug::frame_index(depth(vm, thread), a)") != 1
                or rust.count("(index + 1) as i64") != 1
                or rust.count("Int(level(vm, thread, a)?)") != 2):
            raise ValueError("review host debug frame token resolution")
    if name == "trace_row":
        steps = r"""        let count = (host + failed.len() + debug.stack.len()).saturating_sub(level);
        let mut n = 0;
        while n < count {
            text.extend_from_slice(b"\n\t");
            match trace_row(count, n, host, start, failed.len()) {
                TraceRow::Gap(skip) => {
                    text.extend_from_slice(format!("...\t(skipping {skip} levels)").as_bytes());
                    n += skip;
                }
                TraceRow::Host => text.extend_from_slice(b"[C]: in ?"),
                TraceRow::Failed(i) => text.extend_from_slice(&failed[i].text),
                TraceRow::Live(i) => self.describe_frame(debug, i, &mut text),
            }
            n += 1;
        }"""
        if rust.count(steps) != 1:
            raise ValueError("review traceback projection and skip count")
    if name == "info_extent":
        clauses = """        while i < options.len() && options[i] != 0
            invariant
                i<=options.len(),
                forall |j:int| 0<=j<i ==> flag(#[trigger] options@[j]),
            decreases options.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("debug option prefix annotations changed")
        verus = verus.replace(clauses, "        while i < options.len() && options[i] != 0 {")
        order = [
            "match args.get(offset + 1) {",
            "if options.first() == Some(&b'>') {",
            "let extent = info_extent(options);",
            "let opts = &options[..extent.unwrap_or_default()];",
            "let f = match args.get(offset) {",
            ".debug_position(function, offset + 1, target)",
            "frame_index(state.stack.len(), level)",
            "if extent.is_none() {",
        ]
        body = rust[rust.index("    fn info(&mut self,"):rust.index("    pub(super) fn debug_library(")]
        if any(body.count(x) != 1 for x in order) or sorted(order, key=body.index) != order:
            raise ValueError("review debug option and stack-level validation order")
    if name == "hook_gap":
        expansion = """        if let Some(id) = self.source.take()
            && let Some(Some(closure)) = functions.get(id)
            && let Ok(frame) = closure.compile_frame()
        {
            let gap = hook_gap(frame.proto.max_stack, live);
            let mut cells = self.cells.borrow_mut();
            cells.resize(gap + 1, Value::Nil);
            cells.swap(0, gap);
        }"""
        if rust.count(expansion) != 1 or rust.count("window.expand(") != 1:
            raise ValueError("review on-demand source register projection")
    if name == "transfer_status":
        order = (
            "let success = self.debug_state.pop_success(name);",
            "saved_status = transfer_status(status, success);",
            "if let Some(success) = saved_status {",
            "append(success);",
            "append(at(values, 1));",
            "frame.transfer = (base + 1, count);",
        )
        body = rust.split("fn transfer_values(", 1)[1].split("fn peer_entry(", 1)[0]
        if any(body.count(step) != 1 for step in order) or tuple(sorted(order, key=body.index)) != order:
            raise ValueError("review protected status and error prefix")
    if name == "take_named":
        consume = "take_named(&mut self.hook_vararg, self.stack.len())"
        store = "self.debug_state.hook_vararg = Some((self.debug_state.stack.len(), value));"
        if rust.count(consume) != 1 or rust.count(store) != 1:
            raise ValueError("review hook vararg table ownership")
        for caller in ("vm", "bytevm"):
            code = (ROOT / f"src/{caller}.rs").read_text()
            if code.count("match self.debug_state.take_hook_vararg()") != 1:
                raise ValueError("review named vararg handoff to execution")
        pending = """        if let Some((_, value)) = &self.hook_vararg {
            visit(value);
        }"""
        publish = """            let value = slot.borrow().clone();
            self.debug_state.hook_vararg = Some((self.debug_state.stack.len(), value));"""
        bytevm = (ROOT / "src/bytevm.rs").read_text()
        retirement = """                        if let Some(args) = r.varargs.take() {
                            *args.borrow_mut() = Vec::new();
                        }"""
        dispatch = bytevm.split("Opcode::Varargprep => {", 1)[1].split("Opcode::Getvarg =>", 1)[0]
        if (rust.count(pending) != 1 or rust.count(publish) != 1
                or dispatch.count(retirement) != 1 or dispatch.count("r.write(fixed, value)?;") != 1
                or dispatch.index(retirement) < dispatch.index("r.write(fixed, value)?;")):
            raise ValueError("review pending table root and named argument retirement")
    if name == "hook_top":
        order = (
            "let base = slots.len();",
            "frame.transfer = (base + 1, count);",
            "let limit = hook_top(slots.len(), top, values.len(), fixed_arguments);",
            "for i in slots.len()..limit {",
            "if (!lua || register_top.is_some())",
            "slots.push((Rc::from(temporary), Rc::new(RefCell::new(table))));",
            "let result = self.hook(event);",
            ".take(count)\n                .zip(Rc::make_mut(&mut frame.bindings).drain(base..))",
        )
        transfer = rust.split("fn transfer_values(", 1)[1].split("fn peer_entry(", 1)[0]
        if (any(transfer.count(step) != 1 for step in order)
                or tuple(sorted(order, key=transfer.index)) != order):
            raise ValueError("review register protection and hook writeback")
        extra = """            if let Some(saved) = saved_extra
                && let Some(extra) = frame.replace_extra(saved)
            {
                for (value, edit) in values.iter_mut().skip(count).zip(extra.borrow().iter()) {
                    value.clone_from(edit);
                }
            }"""
        if transfer.count(extra) != 1 or transfer.index(extra) < transfer.index(order[-1]):
            raise ValueError("review separate negative-index writeback")
    if name == "hook_flags":
        clauses = """        while i < mask.len() && mask[i] != 0
            invariant
                i<=mask.len(),
                (call || has(mask@,i as int,b'c'))==has(mask@,0,b'c'),
                (ret || has(mask@,i as int,b'r'))==has(mask@,0,b'r'),
                (line || has(mask@,i as int,b'l'))==has(mask@,0,b'l'),
            decreases mask.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("hook mask annotations changed")
        verus = verus.replace(clauses, "        while i < mask.len() && mask[i] != 0 {")
    if name == "weak_mode":
        clauses = """        while i < mode.len() && mode[i] != 0
            invariant
                i <= mode.len(),
                (keys || appears(mode@,i as int,b'k')) == appears(mode@,0,b'k'),
                (values || appears(mode@,i as int,b'v')) == appears(mode@,0,b'v'),
            decreases mode.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("weak_mode loop annotations changed")
        verus = verus.replace(clauses, "        while i < mode.len() && mode[i] != 0 {")
    if name == "read_groups":
        clauses = """        while pos < data.len()
            invariant
                start <= pos <= data.len(),
                parse(data@, start as int, 0) == parse(data@, pos as int, value as int),
            decreases data.len() - pos,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("read_groups loop annotations changed")
        verus = verus.replace(clauses, "        while pos < data.len() {")
    if name == "emit_immediate":
        # Rust elides the unit return type. Verus names the result.
        rust = re.sub(r"^(pub\(super\) fn emit_immediate\(.*\)) \{$",
                      r"\1 -> () {", rust, flags=re.M)
        record = r"^pub\(super\) struct Immediate \{\n.*?^\}$"
        definitions = re.findall(record, rust, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(record, verus, re.M | re.S):
            raise ValueError("Immediate fields mismatch")
    if name == "parked_suffix":
        clauses = """
            invariant
                n<=frames.len(),
                forall |j:int| n<=j<frames.len() ==> #[trigger] eligible(frames@[j],thread,depth),
            decreases n,
        {"""
        use = """        let first = parked_suffix(&self.parked, thread, depth);
        for frame in self.parked[first..].iter_mut().rev() {
            if let Some(cells) = self.slots.get_mut(frame.slots.clone()) {
                <Slot as super::CloseTarget>::detach(cells);
                frame.detached = true;
            }
        }"""
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        capture = """        let start = self.slots.len();
        self.slots.extend_from_slice(targets);
        self.parked.push(Parked {
            slots: start..self.slots.len(),
            thread,
            depth,
            detached: false,
        });"""
        detach = """        for target in targets {
            let value = target.borrow().clone();
            *target = Rc::new(RefCell::new(value));
        }"""
        replay = """        if let Some(frame) = self.parked.pop()
            && failed
            && frame.detached
            && let Some(cells) = self.slots.get(frame.slots)
            && let Some(dst) = targets.get_mut(..cells.len())
        {
            dst.clone_from_slice(cells);
        }"""
        if (verus.count(clauses) != 1 or rust.count(use) != 1 or rust.count(capture) != 1
                or vm.count(detach) != 1 or rust.count(replay) != 1):
            raise ValueError("review marker boundary, active root detachment and prefix restoration")
        verus = verus.replace(clauses, " {")
    if name == "slot_prefix":
        if rust.count("use std::rc::Rc;") != 1:
            raise ValueError("root cell identity must use std::rc::Rc")
        clauses = """
            invariant
                n<=old.len(), n<=want.len(),
                forall |j:int| 0<=j<n ==> old@[j]==want@[j],
            decreases old.len()-n,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("slot_prefix loop annotations changed")
        verus = verus.replace(clauses, " {")
    if name == "root_slots":
        rust = re.sub(r"^(fn root_slots\(.*\)) \{$", r"\1 -> () {", rust, flags=re.M)
        assertion = ("        assert(original.take(base+fixed+shared) =~= original.take(base as int)"
                     "+regs@.take(fixed as int)+captures@.take(shared as int));\n")
        if verus.count(assertion) != 1:
            raise ValueError("root_slots extensional equality lemma changed")
        verus = verus.replace(assertion, "")
    if name == "capture_position":
        clauses = """        while n != 0
            invariant
                n <= names.len(),
                name@!="_ENV"@,
                forall |env:Seq<(String,usize)>| #[trigger] projected(names@,env)
                    ==> lookup(env,name@,n as nat)==lookup(env,name@,names@.len()),
            decreases n,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("capture_position loop annotations changed")
        verus = verus.replace(clauses, "        while n != 0 {")
    if name == "abc_bits":
        call = """        let op = mnemonic(name).ok_or("unknown opcode")?;
        Ok(Self::abc_op(op, a, b, c, k))"""
        typed = """    pub(crate) fn abc_op(op: Opcode, a: u8, b: u8, c: u8, k: bool) -> Self {
        Self(abc_bits(op as u8, a, b, c, k))
    }"""
        emit = "Instruction::abc_op(op, byte(a)?, byte(b)?, byte(c)?, k).0"
        codegen = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
        if rust.count(call) != 1 or rust.count(typed) != 1 or codegen.count(emit) != 1:
            raise ValueError("ABC mnemonic lookup or encoder changed")
    if name == "snapshot_holes":
        scan = """fn scalar_prefix(tail: &[Value]) -> Option<usize> {
    let holes = hole_prefix(tail);
    tail[holes..].iter().all(scalar).then_some(holes)
}"""
        if (rust.count(scan) != 1
                or rust.count("&& let Some(known_nils) = scalar_prefix(&vals[fixed..])") != 1
                or rust.count("let holes = snapshot_holes(tail, self.spill.known_nils);") != 1
                or rust.partition("mod tests {")[0].count("known_nils") != 6):
            raise ValueError("review cached nil run adoption, clipping and invalidation")
    if name == "hole_prefix":
        clauses = """        while n < tail.len() && matches!(tail[n], Value::Nil)
            invariant n <= tail.len(),
                forall |j:int| 0 <= j < n ==> #[trigger] tail@[j] == Value::Nil,
            decreases tail.len()-n,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("hole_prefix annotations changed")
        verus = verus.replace(clauses, "        while n < tail.len() && matches!(tail[n], Value::Nil) {")
    if name == "local_slot":
        # Ignore only the exact proof clauses between the condition and
        # opening brace. Keep both loop control and loop body in the check.
        clauses = """        while n != 0
            invariant
                n <= locals.len(),
                lookup(locals@, name@, n as nat) == lookup(locals@, name@, locals@.len()),
            decreases n,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("local_slot loop annotations changed")
        verus = verus.replace(clauses, "        while n != 0 {")
    if name == "caller_slots":
        clauses = """        while i < bases.len()
            invariant i<=bases.len(),overlap<=i,overlap==direct_calls(bases@,id,i as int),
            decreases bases.len()-i,
        {"""
        method = """    pub(super) fn gc_prefix(&self, thread: usize, frames: usize) -> usize {
        let prefix = thread_prefix(&self.call_bases, thread);
        caller_slots(&self.call_bases, thread, prefix, frames)
    }"""
        begin = """            let saved_roots = if direct {
                // The wire includes the error handler after the arguments.
                // The callee begins above the caller's function slot.
                let base = call_prefix(prefix, stack.values.len(), count(a)?);
                let peer = self.peer.as_mut().unwrap();
                let saved = peer.call_roots.len();
                let keep = base.saturating_sub(prefix).saturating_sub(1);
                for value in stack.values.iter().take(keep) {
                    if matches!(
                        value,
                        Table(_) | Userdata(_) | Function(_) | Thread(_) | Bytes(_)
                    ) {
                        peer.call_roots
                            .push((id, self.debug_state.stack.len(), value.clone()));
                    }
                }
                peer.call_bases.push((id, base));
                Some(saved)
            } else {
                None
            };"""
        end = """            if let Some(saved) = saved_roots {
                let peer = self.peer.as_mut().unwrap();
                peer.call_bases.pop();
                peer.call_roots.truncate(saved);
            }"""
        if verus.count(clauses) != 1 or any(rust.count(part) != 1 for part in (method, begin, end)):
            raise ValueError("review direct host call overlap with active frames")
        verus = verus.replace(clauses, "        while i < bases.len() {")
    if name == "thread_prefix":
        clauses = """        while i > 0
            invariant
                i<=bases.len(),
                forall |j:int| i<=j<bases.len() ==> (#[trigger] bases@[j]).0!=id,
            decreases i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("thread prefix loop annotations changed")
        verus = verus.replace(clauses, "        while i > 0 {")
    if name == "continuation_boundary":
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        child = """                    let outer = std::mem::take(&mut self.threads.peer_recovered);
                    let call = self.host_callk(stack, close, protected, a, b, (handle, errslot));
                    let recovered = std::mem::replace(&mut self.threads.peer_recovered, outer);
                    call.map(|(status, values)| {
                        if continuation_boundary(status, protected, recovered) {
                            paused = Some((status, handle, values));
                            (1, vec![])
                        } else {
                            (status, vec![])
                        }
                    })"""
        handoff = """                if status == 1 {
                    return Ok(values);
                }
                // The C caller has unwound. A successful child recovered
                // below this frame, so unroll the parent with LUA_YIELD.
                self.threads.peer_recovered = true;
                self.native_depth = self.threads.peer_resume_depth;
                let dispatch = if status == 0 {
                    Reply::ResumeYield
                } else {
                    Self::host_error_dispatch(status)
                };
                send(dispatch, handle, &(id as i64).to_le_bytes())?;"""
        if (rust.count(child) != 1 or rust.count(handoff) != 1
                or coroutine.count("(self.threads.peer_recovered, self.threads.peer_resume_depth) = parent;") != 1
                or coroutine.count("std::mem::replace(&mut self.threads.peer_resume_depth, self.native_depth)") != 1):
            raise ValueError("review continuation recovery and nested resume scopes")
    if model == "host_stack" and name == "worker_room":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        adapter = (ROOT / "c-host/alloc.inc").read_text(encoding="utf8")
        dispatch_limit = """    #[inline]
    fn dispatch_limit(&self, target: &Value, here: &gc::Mark) -> usize {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.depth >= 64 {
            return self
                .host_worker_call_limit(target, std::ptr::from_ref(here).addr())
                .unwrap_or(64);
        }
        let _ = (target, here);
        64
    }"""
        eval_dispatch_limit = """    fn eval_dispatch_limit(&self, here: &gc::Mark) -> usize {
        let limit = self.expression_depth_limit();
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.depth >= 64
            && limit > 64
            && !host_api::worker_has_room(std::ptr::from_ref(here).addr())
        {
            return 64;
        }
        let _ = here;
        limit
    }"""
        expression_limit = """    fn expression_depth_limit(&self) -> usize {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if (self.sync_dispatches > 0 || self.library_dispatches > 0) && self.peer.is_some() {
            return library_worker_limit(self.library_dispatches);
        }
        64
    }"""
        conversion = """        let charged = vm.debug_state.locals.last().is_some();
        if charged && super::native_call_full(vm.native_depth, vm.sync_dispatches) {
            return Err("C stack overflow".into());
        }
        vm.native_depth += usize::from(charged);
        let outcome = self.call(vm, method, vec![value], None, args);
        vm.native_depth -= usize::from(charged);"""
        if (vm.count(dispatch_limit) != 1 or vm.count(eval_dispatch_limit) != 1 or
                vm.count(expression_limit) != 1 or
                (ROOT / "src/meta.rs").read_text(encoding="utf8").count(conversion) != 1):
            raise ValueError("review mixed worker guard and conversion charge")
        library_transfer = """    fn native_library_transfer(
        &mut self,
        target: Value,
        args: Values,
        transfer: bool,
    ) -> Result<Values> {
        if native_call_full(self.native_depth, self.sync_dispatches) {
            return Err("C stack overflow".into());
        }
        self.library_dispatches += 1;
        self.sync_dispatches += 1;
        let result = if transfer {
            self.native_subcall_transfer(target, args, true)
        } else {
            self.native_subcall(target, args)
        };
        self.sync_dispatches -= 1;
        self.library_dispatches -= 1;
        // Run the handler before the library drops the callback's
        // editable slots. Nested transfers reuse a transformed error.
        if let Err(message) = &result {
            self.failed_normal_close(message);
        }
        result
    }"""
        library_metamethod = """    fn library_metamethod(
        &mut self,
        target: Value,
        args: Values,
        event: &'static str,
        transfer: bool,
    ) -> Result<Value> {
        // Named dispatch charges the native call. Track the live library
        // frame separately so it can use the mixed worker stack budget.
        self.library_dispatches += 1;
        let result =
            self.invoke_named_with_transfer(target, args, Some((event, "metamethod")), transfer);
        self.library_dispatches -= 1;
        Ok(result?.into_iter().next().unwrap_or(Value::Nil))
    }"""
        gmatch = (ROOT / "src/gmatch.rs").read_text(encoding="utf8")
        table = (ROOT / "src/table.rs").read_text(encoding="utf8")
        if (vm.count(library_transfer) != 1
                or vm.count(library_metamethod) != 1
                or vm.count("self.native_library_transfer(target, operands, live.is_some())") != 1
                or gmatch.count("vm.native_library_transfer(target, captures, true)?") != 1
                or gmatch.count("vm.library_metamethod(function, args, event, true)") != 1
                or table.count("self.native_library_transfer(cmp.clone(), vec![a.clone(), b.clone()], true)?") != 1
                or table.count("self.native_library_transfer(cmp, vec![left, right], true)") != 1
                or table.count("self.library_metamethod(function, args, event, true)") != 1
                or table.count("self.library_metamethod(function, arguments, event, false)") != 1):
            raise ValueError("review native library callback charge and repayment")
        pairs = """    fn native_pairs(&mut self, mut args: Values, caller: Option<gc::Mark>) -> Result<Values> {
        let first = args[0].clone();
        let Some(method) = self.metamethod(&first, "__pairs") else {
            return Ok(vec![Value::Native("next"), first, Value::Nil, Value::Nil]);
        };
        if native_call_full(self.native_depth, self.sync_dispatches) {
            return Err("C stack overflow".into());
        }
        let mut slots = meta::NativeCallbackSlots::new(caller);
        self.sync_dispatches += 1;
        self.library_dispatches += 1;
        let results = slots.call(self, method, vec![first], None, &mut args);
        self.library_dispatches -= 1;
        self.sync_dispatches -= 1;
        slots.finish(self);
        let mut results = results?;
        results.resize(4, Value::Nil);
        Ok(results)
    }"""
        pairs_entry = '"pairs" if !args.is_empty() => self.native_pairs(args, caller.copied()),'
        if vm.count(pairs) != 1 or vm.count(pairs_entry) != 1:
            raise ValueError("review pairs callback charge, repayment and result selection")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        heap_pairs_enter = """                ByteExit::TailCall(target @ Value::Native("pairs"), mut args)
                    if !args.is_empty() =>
                {
                    let visible = self.trace_heap_entry(stack, traced, synchronous_library);
                    if visible {
                        self.debug_state.push(target.clone());
                        self.transfer_hook("call", &mut args)?;
                    }
                    if !tail
                        && redirects == 0
                        && let Some(Activation::Lua(caller)) = stack.last()
                    {
                        caller.release_arguments(self, &target, &args);
                    }
                    let value = args[0].clone();
                    let method = self.metamethod(&value, "__pairs");
                    let bindings = if visible {
                        self.debug_state.retain_native(args.into_iter());
                        self.debug_state.locals.last().unwrap().bindings.clone()
                    } else {
                        Rc::new(
                            args.into_iter()
                                .map(|value| (Rc::from("(C temporary)"), Slot::new(value.into())))
                                .collect(),
                        )
                    };
                    for (_, slot) in bindings.iter() {
                        self.roots.slot(slot);
                    }
                    let charged = method.is_some();
                    if charged {
                        if super::native_call_full(self.native_depth, self.sync_dispatches) {
                            return Err("C stack overflow".into());
                        }
                        self.native_depth += 1;
                    }
                    stack.push(Activation::Pairs(PairsSlots(bindings, charged)));
                    action = if let Some(method) = method {
                        ByteExit::TailCall(method, vec![value])
                    } else {
                        ByteExit::Return(vec![Value::Native("next"), value, Value::Nil, Value::Nil])
                    };
                    continue;
                }"""
        heap_pairs_return = """                        let _pairs = match stack.pop() {
                            Some(Activation::Pairs(row)) => {
                                if row.1 && self.native_depth > native_floor {
                                    self.native_depth -= 1;
                                }
                                values.resize(4, Value::Nil);
                                Some(row)
                            }"""
        heap_pairs_recover = """            if coroutine_resume {
                self.native_depth = native_floor;
                for entry in stack.iter_mut() {
                    if let Activation::Pairs(row) = entry {
                        row.1 = false;
                    }
                }
            } else {
                for entry in &mut stack[index + 1..] {
                    if let Activation::Substitution(frame) = entry
                        && std::mem::take(&mut frame.charged)
                    {
                        self.sync_dispatches -= 1;
                    }
                    let charged = match entry {
                        Activation::Lua(frame) => std::mem::take(&mut frame.native_dispatch),
                        Activation::Pairs(row) => std::mem::take(&mut row.1),
                        _ => false,
                    };
                    if charged && self.native_depth > native_floor {
                        self.native_depth -= 1;
                    }
                }
            }"""
        heap_pairs_park = """        self.native_depth = outer_depth;
        for entry in &mut stack {
            if let Activation::Pairs(row) = entry {
                row.1 = false;
            }
        }"""
        library_heap_route = """            if self.depth >= 20
                && (self.byte_functions.contains_key(&id)
                    || self.functions.get(id).is_some_and(Option::is_some))
                && let Some(outer) = enter_library_heap(
                    &mut self.library_heap_active,
                    self.library_dispatches,
                    self.protected_library_depth,
                )
            {
                let result = self.run_deep_call(f, args);
                return leave_library_heap(&mut self.library_heap_active, outer, result);
            }"""
        library_yield_guard = """                ByteExit::TailCall(Value::Native("coroutine.yield"), mut args)
                    if self.library_dispatches == 0
                        || self.threads.yield_depth == Some(self.depth + 1) =>
                {
                    if self.threads.yield_depth == Some(self.depth + 1) {
                        self.roots.values(&args);
                        self.debug_state.push(Value::Native("coroutine.yield"));
                        self.transfer_hook("call", &mut args)?;
                    }
                    return Ok(Stop::Yield(args));
                }"""
        ipairs_scope = """            Ok(meta::Operation::Call(method, arguments, event)) => {
                args.push(index);
                let mut slots = meta::NativeCallbackSlots::new(caller);
                self.library_dispatches += 1;
                let results = slots.call(
                    self,
                    method,
                    arguments,
                    Some((event, "metamethod")),
                    &mut args,
                );
                self.library_dispatches -= 1;
                slots.finish(self);
                (args.pop().unwrap(), at(&results?, 0))
            }"""
        if (coroutine.count("struct PairsSlots(Bindings, bool);") != 1
                or coroutine.count(heap_pairs_enter) != 1
                or coroutine.count(heap_pairs_return) != 1
                or coroutine.count(heap_pairs_recover) != 1
                or coroutine.count(heap_pairs_park) != 1):
            raise ValueError("review heap pairs charge, return, recovery and parking")
        if (vm.count(library_heap_route) != 1
                or vm.count("            protected_library_depth: 0,") != 1
                or vm.count(ipairs_scope) != 1
                or coroutine.count(library_yield_guard) != 1):
            raise ValueError("review library callback scope, heap dispatch routing and yield guard")
        deeper = """        let limit = self.dispatch_limit(&f, &mark);
        let result = self.guarded_to(limit, |vm| {
            vm.debug_call(f, args, name, retain_failure, retained)
        });"""
        worker_limit = """    #[cfg(all(feature = "c-host", target_os = "linux"))]
    #[cold]
    fn host_worker_call_limit(&self, target: &Value, here: usize) -> Option<usize> {
        self.peer.as_ref()?;
        if !host_api::worker_has_room(here) {
            return None;
        }
        if self.sync_dispatches > 0 || self.library_dispatches > 0 {
            // A Lua callback can hold both a library activation and an
            // extra guest frame while reentering the C host.
            return Some(library_worker_limit(self.library_dispatches));
        }
        // A callable receiver can redirect to the same C callback as a
        // direct call. Classify it without executing hooks or charging a
        // native level for the redirect itself.
        let resolved;
        let id = match target {
            Value::Function(id) => id,
            // Library callbacks such as readers, loaders and __tostring run
            // through lua_call, so mixed reentry consumes native depth too.
            Value::Native(_) if self.host_call_reentered() && self.native_depth < NATIVE_LIMIT => {
                return Some(NATIVE_LIMIT * 2 + 64);
            }
            Value::Native(_) => return None,
            _ => {
                resolved = self.check_call_chain(target).ok()?;
                let Value::Function(id) = &resolved else {
                    return None;
                };
                id
            }
        };
        let lua_closure = |id: &usize| {
            self.byte_functions.contains_key(id)
                || self.functions.get(*id).is_some_and(Option::is_some)
        };
        let callback = matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h > 0);
        // Negative handles are library functions exposed to the C host.
        let library = matches!(self.callbacks.get(id), Some(Callback::Peer(h)) if *h < 0);
        let mixed = self.host_call_reentered()
            && (library
                || lua_closure(id)
                || callback
                    && self.depth >= NATIVE_LIMIT
                    && self
                        .debug_state
                        .stack
                        .iter()
                        .rev()
                        .any(|frame| matches!(frame, Value::Function(id) if lua_closure(id))));
        if mixed && self.native_depth < NATIVE_LIMIT {
            // A C API call is charged once by its protected boundary,
            // even when both a heap Lua frame and a C callback follow.
            // Bound that extra VM nesting separately from native_depth.
            Some(NATIVE_LIMIT * 2 + 64)
        } else if callback {
            Some(NATIVE_LIMIT)
        } else {
            None
        }
    }"""
        reentry = """    pub(super) fn host_call_reentered(&self) -> bool {
        self.peer.as_ref().is_some_and(|peer| {
            peer.call_bases.len() > 1
                && peer
                    .call_bases
                    .last()
                    .is_some_and(|(id, _)| *id == self.threads.current)
        })
    }"""
        depth_guard = """    fn guarded_to<T>(&mut self, limit: usize, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        if self.depth >= limit {
            return Err("C stack overflow".into());
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }"""
        bounds = """        if (!pthread_attr_getstack(&attr,&base,&size)
                && worker_interval((uintptr_t)base,size,here)) {
            low=(uintptr_t)base;
            high=low+size;
        }"""
        native_cutoff = """        let overflow = protected_native_error(self.native_depth, 0);
        if let Some(error) = overflow
            && reject_protected_overflow(self.native_depth, handler.is_some())
        {
            return Ok(vec![Value::Bool(false), bytes(error)]);
        }
        let previous_trace = self.debug_state.failed.take();
        self.debug_state.failed = handler.as_ref().map(|_| Vec::new());
        self.native_depth += 1;"""
        direct_steps = (
            native_cutoff,
            """        let outcome = if let Some(error) = overflow {
            Err(error.into())
        } else if let Some(caller) = caller {""",
            """                let handled = if let Some(f) = finish_close_error(handler) {
                    self.retry_handler(f, slot, &msg)
                } else {
                    self.take_protected_error(&msg)
                };""",
            """        self.native_depth -= 1;
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if name == "call" {""",
        )
        if (any(vm.count(step) != 1 for step in direct_steps)
                or [vm.index(step) for step in direct_steps]
                != sorted(vm.index(step) for step in direct_steps)):
            raise ValueError("review direct protection charge and handler-only overflow order")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        nested_cutoff = """        if self.native_depth + 1 >= super::NATIVE_LIMIT {
            return Ok((false, vec![Value::Bool(false), bytes("C stack overflow")]));
        }
        let original = self.debug_state.stack.len();"""
        redirect_bound = """fn next_redirect(count: u8) -> Option<u8> {
    if count >= 15 { None } else { Some(count + 1) }
}"""
        raw_redirect = """    pub(super) fn call_redirect(&self, value: &Value, redirects: &mut u8) -> Result<Value, String> {
        let next = self
            .metamethod(value, "__call")
            .ok_or_else(|| self.typed_message(b"attempt to call a ", value, b" value"))?;
        *redirects = next_redirect(*redirects).ok_or("'__call' chain too long")?;
        Ok(next)
    }"""
        checked_chain = """    pub(super) fn check_call_chain(&self, value: &Value) -> Result<Value, String> {
        let mut redirects = 0;
        let mut receiver = self.call_redirect(value, &mut redirects)?;
        while !matches!(receiver, Value::Function(_) | Value::Native(_)) {
            receiver = self.call_redirect(&receiver, &mut redirects)?;
        }
        Ok(receiver)
    }"""
        diagnostics = (ROOT / "src/diagnostics.rs").read_text(encoding="utf8")
        if any(diagnostics.count(block) != 1 for block in (redirect_bound, raw_redirect, checked_chain)):
            raise ValueError("review bounded raw __call classification for worker admission")
        if (vm.count(deeper) != 1 or vm.count(depth_guard) != 1 or vm.count(worker_limit) != 1
                or coroutine.count(nested_cutoff) != 1
                or vm.count("const NATIVE_LIMIT: usize = 200;") != 1 or rust.count(reentry) != 1
                or adapter.count(bounds) != 1
                or adapter.count("run_vm(publish_fd,(uintptr_t)arg,hooks_pending,(uintptr_t)s->state,low,high);") != 1
                or rust.count("cell.get().is_some_and(|p| worker_room(p.low, p.high, here))") != 1):
            raise ValueError("review worker stack interval and deep callback admission")
    if model == "host_stack" and name == "resumed_prefix":
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        scope = """        if !matches!(&self.threads.peer_failure, Some(f) if f.id == id)
            || thread_prefix(&peer.call_bases, id) != 0
        {
            return self.host_run(s, closing, None);
        }
        peer.call_bases.push((id, self.threads.resumed_prefix(id)));
        let outcome = self.host_run(s, closing, None);
        self.peer.as_mut().unwrap().call_bases.pop();
        outcome"""
        if (host.count(scope) != 1 or host.count("self.host_callback_session(") != 2):
            raise ValueError("review resumed callback prefix publication")
        rust = rust.replace("pub(super) fn resumed_prefix(", "fn resumed_prefix(")
        # This method is one scope deeper inside the stack model.
        verus = re.sub(r"^    ", "", verus, flags=re.M)
    if model == "host_stack" and name != "resumed_prefix":
        limits = rust
        if name == "library_worker_limit":
            limits = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
            for source in (rust, verus):
                if source.count("const NATIVE_LIMIT: usize = 200;") != 1:
                    raise ValueError("library worker native threshold changed")
        for source in (limits, verus):
            if source.count("const MAX: usize = 1_000_000;") != 1:
                raise ValueError("host stack maximum changed")
    if name == "load_splits":
        chunk = (ROOT / "src/chunk.rs").read_text(encoding="utf8")
        dump = (ROOT / "src/dump.rs").read_text(encoding="utf8")
        blocks = (
            "const MAX_BYTES: usize = 64 * 1024 * 1024;",
            """    fn end(&mut self, literal: bool) {
        if FRAMED {
            let mark = u32::from(literal) << 31;
            self.ends.push(self.data.len() as u32 | mark);
        }
    }""",
            """    fn string(&mut self, value: Option<&'a [u8]>) -> WireResult<()> {
        let Some(s) = value else {
            self.byte(0);
            self.byte(0);
            return Ok(());
        };
        self.remaining_bytes =
            string_budget(self.remaining_bytes, s.len()).ok_or("string budget exceeded")?;
        if let Some(id) = self.strings.remember(s) {
            self.byte(0);
            self.var(id);
        } else {
            self.var(string_field(s.len()));
            if s.len() > self.data.capacity() {
                // A large literal dominates this growth. Reserve its
                // terminator and some trailing metadata in the same step.
                self.data.reserve(s.len().saturating_add(64));
            }
            self.data.extend_from_slice(s);
            self.data.push(0);
            self.end(true);
        }
        Ok(())
    }""",
            """    writer.proto(proto, 0)?;
    if writer.data.len() > MAX_BYTES {
        return Err("chunk too large".into());
    }
    Ok(writer)
}""",
            """pub(crate) fn dump_indexed(
    proto: &Proto,
    strip: bool,
    mut remember: impl FnMut(&[u8], i64) -> Result<()>,
) -> Result<Vec<u8>> {
    let writer = encode_writer::<true>(proto, strip, u8::MAX)?;
    let mut start = 0;
    let mut saved = 0;
    for word in writer.ends {
        let end = (word & 0x7fff_ffff) as usize;
        if word >> 31 != 0 {
            let literal = writer
                .data
                .get(start..end)
                .and_then(|v| v.strip_suffix(&[0]))
                .ok_or("invalid literal block")?;
            saved += 1;
            remember(literal, saved)?;
        }
        start = end;
    }
    Ok(writer.data)
}""",
        )
        constants = (ROOT / "verification/fragments/constants.rs").read_text(encoding="utf8")
        if constants.count("fn reserved_literal_write(") != 1 or constants.count("proof fn literal_end_payload(") != 1:
            raise ValueError("review literal reservation byte and end projection")
        call = """        let encoded = crate::chunk::dump_indexed(proto, strip, |literal, index| {
            self.checked_set(
                table,
                super::Key::bytes(literal.to_vec()),
                Value::Int(index),
            )
        });"""
        if any(chunk.count(block) != 1 for block in blocks) or dump.count(call) != 1:
            raise ValueError("review writer literal tags, callback order and directory bounds")
    if name == "constant_words":
        if rust.count("const SMALL: usize = 8;") != 1:
            raise ValueError("compiler inline literal capacity changed")
    if name == "callback_target":
        resume = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        direct = """            let thread = self.threads.current;
            let prefix = thread_prefix(&self.peer.as_ref().unwrap().call_bases, thread);
            if prefix != 0 && !self.callback_space(thread, prefix, args.len())? {
                self.host_forget_frames();
                self.host_quota_error()?;
            }"""
        fresh = """        if needs_body
            && let Some(Value::Function(function)) = slots.last()
            && matches!(self.callbacks.get(function), Some(super::Callback::Peer(h)) if *h > 0)
            && !self.callback_space(id, slots.len(), nargs)?
        {
            let memory = bytes("not enough memory");
            self.begin_refusal_reset(id, memory.clone());
            slots.extend(args);
            slots.push(memory);
            let n = resume_count(true, false, slots.len(), 0).ok_or("stack overflow")?;
            return Ok((4, n.to_le_bytes().to_vec()));
        }
        if needs_body && let Some(body) = slots.pop() {"""
        if (rust.count(direct) != 1 or resume.count(fresh) != 1
                or rust.count("let target = callback_target(prefix, values, capacity)") != 1
                or rust.count("self.grow_host_stack(id, target)") != 1):
            raise ValueError("review C entry frame reservation and refusal")
    if name == "thread_baseline":
        stacks = """    pub(super) fn thread_cost(&self, threads: &super::coroutine::Threads) -> u128 {
        let mut total = thread_baseline(threads.test_count() - 1);
        for (&id, &(bytes, frames)) in &self.stack_bytes {
            if threads.has_thread(id) {
                total = replace_thread(total, bytes, frames);
            }
        }
        total
    }"""
        if rust.count(stacks) != 1:
            raise ValueError("review thread inventory and override filtering")
    if name == "prototype_bytes":
        chunk = (ROOT / "src/chunk.rs").read_text(encoding="utf8")
        walk = """    fn guest_prototype_bytes(&self, strings: &mut StringCensus) -> u128 {
        let mut seen = BTreeSet::<ProtoKey>::new();
        let mut bytes = 0;
        // Keep lowered literal owners alive throughout the census. A
        // temporary address must never be reused as a long string ID.
        let mut lowered = Vec::new();
        let mut sources = BTreeSet::new();
        let root = self.debug_state.root_chunk.iter().map(Rc::as_ref);
        for closure in root.chain(self.functions.iter().flatten().map(Rc::as_ref)) {
            if sources.insert(Rc::as_ptr(&closure.lines.statements))
                && let Ok(frame) = closure.compile_frame()
            {
                lowered.push(frame);
            }
        }
        let decoded = self.byte_functions.values().map(|f| f.as_ref());
        for function in decoded.chain(&lowered) {
            let mut pending = vec![(&function.proto, &function.origin)];
            while let Some((proto, origin)) = pending.pop() {
                if !seen.insert(Rc::as_ptr(&origin.key)) {
                    continue;
                }
                bytes += prototype_bytes(
                    [
                        proto.protos.len(),
                        proto.constants.len(),
                        proto.debug.locals.len(),
                        proto.upvalues.len(),
                        proto.code.len(),
                        proto.debug.line_deltas.len(),
                        proto.debug.absolute_lines.len(),
                    ],
                    proto.flags & crate::chunk::PF_FIXED != 0,
                );
                for item in &proto.constants {
                    if let crate::chunk::Constant::Bytes(text) = item
                        && !fixed_host_string(text)
                    {
                        bytes += strings.charge(super::ByteKey::Shared(text.clone()));
                    }
                }
                let mut owners = origin.names.iter();
                for name in crate::codegen::Origin::names(proto) {
                    if name.len() > crate::chunk::MAX_SHORT_STRING {
                        if let Some(owner) = owners.next() {
                            bytes += strings.charge(super::ByteKey::Shared(owner.clone()));
                        } else {
                            bytes += string_bytes(name.len(), true);
                        }
                    } else if !fixed_host_string(name) {
                        bytes += strings.charge(super::ByteKey::Shared(Rc::new(name.clone())));
                    }
                }
                pending.extend(proto.protos.iter().zip(origin.children().iter()));
            }
        }
        bytes
    }"""
        if (rust.count(walk) != 1 or chunk.count("pub(crate) const PF_FIXED: u8 = 4;") != 1
                or chunk.count("pub(crate) const MAX_SHORT_STRING: usize = 40;") != 1):
            raise ValueError("review prototype identities, vector ownership and text charging")
    if name == "external_bytes":
        gc = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        exports = """                    bytes += 1624 + 128 * 8 + peer.thread_cost(&self.threads);
                    bytes += u128::from(peer.extra_string_kib) * 1024;
                    bytes += strings.charge(super::ByteKey::Borrowed(b"not enough memory"));
                    for (length, key) in peer.string_exports() {
                        bytes += match key {
                            Some(key) => strings.charge(key),
                            None => string_bytes(length, true),
                        };
                    }
                    for (ptr, owned) in peer.external_layout() {
                        strings.external.insert(ptr);
                        bytes += super::host_lifetime::external_bytes(owned);
                    }
                }
                if let Some(memory) = &self.test_heap {
                    for text in &memory.fixed_strings {
                        if text.strong_count() != 0 && strings.external.insert(text.as_ptr()) {
                            bytes += 32; // Borrowed TString header, not the fixed payload.
                        }
                    }
                }
                bytes += self.guest_prototype_bytes(&mut strings);"""
        if gc.count(exports) != 1:
            raise ValueError("review export and external string census order")
    if name == "cell_cost":
        closures = """                let mut seen = BTreeSet::new();
                let root = self
                    .debug_state
                    .root_chunk
                    .as_ref()
                    .and_then(|chunk| chunk.locals.get("_ENV"));
                if let Some(slot) = root {
                    seen.insert(super::Rc::as_ptr(slot));
                }
                let mut charge = |slot: &Slot| cell_cost(seen.insert(Rc::as_ptr(slot)));
                for closure in self.functions.iter().flatten() {
                    bytes += closure_bytes(false, closure.locals.len());
                    bytes += closure.locals.values().map(&mut charge).sum::<u128>();
                }
                for function in self.byte_functions.values() {
                    bytes += closure_bytes(false, function.upvalues.len());
                    bytes += function.upvalues.iter().map(&mut charge).sum::<u128>();
                }
                for slots in self.callback_slots.values() {
                    bytes += closure_bytes(true, slots.len());
                }"""
        if rust.count(closures) != 1:
            raise ValueError("review shared upvalue identity and closure census order")
    if name == "string_bytes":
        rust = rust.replace("pub(super) fn string_bytes(", "fn string_bytes(")
        charge = """impl StringCensus {
    fn charge(&mut self, key: super::ByteKey) -> u128 {
        if let super::ByteKey::Shared(bytes) = &key
            && self.external.contains(&Rc::as_ptr(bytes))
        {
            return 0;
        }
        let len = key.as_slice().len();
        let fresh = if len <= 40 {
            self.short.insert(key)
        } else {
            self.long.insert(key.as_slice().as_ptr())
        };
        string_bytes(len, fresh)
    }
}"""
        if rust.count(charge) != 1:
            raise ValueError("review external owner exclusion and string identity projection")
    if name == "string_field":
        if rust.count("small: [&'a [u8]; 12],") != 1:
            raise ValueError("chunk inline string capacity changed")
    if name == "select_prefix":
        clauses = """        while i < counts.len() && slots <= total.saturating_mul(3)
            invariant
                histogram(counts@,total),
                i <= counts.len(),
                i < counts.len() ==> slots == width(i as nat),
                filled == prefix(counts@,i as nat),
                (capacity,sparse) == largest(counts@,i as nat,total),
            decreases counts.len()-i,
        {"""
        if verus.count(clauses) != 1:
            raise ValueError("select_prefix loop annotations changed")
        verus = verus.replace(clauses, "        while i < counts.len() && slots <= total.saturating_mul(3) {")
        for stmt in ("            proof { assert(prefix(counts@,i as nat+1) <= total); }",
                     "        proof { cutoff(counts@,i as nat,counts.len() as nat,total); }"):
            if verus.count(stmt) != 1:
                raise ValueError("select_prefix proof statement changed")
            verus = verus.replace(stmt + "\n", "")
    if name == "overflow_site":
        transition = """        if self.native_depth == super::NATIVE_LIMIT - 1 {
            let previous = self.debug_state.overflow_site.take();
            let location = if result.is_err() && previous.is_none() {
                self.error_location(0).unwrap_or_default()
            } else {
                Vec::new()
            };
            self.debug_state.overflow_site = overflow_site(previous, result.is_ok(), location);
        }"""
        if rust.count(transition) != 1:
            raise ValueError("review native overflow source propagation")
    if name == "next_handler_depth":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        for source in (vm, verus):
            if source.count("const NATIVE_LIMIT: usize = 200;") != 1:
                raise ValueError("review handler overflow and reserve depth")
        diagnostic = """    pub(super) fn generated_diagnostic(&mut self, message: &str) -> Value {
        self.diagnostic_value(super::bytes(message))
    }

    pub(super) fn diagnostic_value(&mut self, value: Value) -> Value {
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if let Err(reason) = self.host_string_result(&value) {
            return self
                .pending_error
                .take()
                .unwrap_or_else(|| super::bytes(&reason));
        }
        value
    }

    pub(super) fn take_protected_error(&mut self, message: &str) -> Value {
        match self.pending_error.take() {
            Some(Value::Nil) => self.generated_diagnostic("<no error object>"),
            Some(value) => value,
            None => self.generated_diagnostic(message),
        }
    }"""
        entry = """        let previous = self.threads.overflow_handler;
        // Explicit error objects can have the same text as a VM overflow.
        if self.pending_error.is_none() && message == super::coroutine::STACK_OVERFLOW {
            self.threads.overflow_handler = Some(self.threads.current);
        }
        let mut error = self
            .pending_error
            .take()
            .unwrap_or_else(|| self.generated_diagnostic(message));
        #[cfg(feature = "c-host")]
        if self.host_allocation_error(&error) {
            self.threads.overflow_handler = previous;
            return error;
        }
"""
        marker = """    pub(super) fn host_allocation_error(&self, error: &Value) -> bool {
        matches!(error, Bytes(s) if self.peer.as_ref().is_some_and(|peer| {
            peer.allocation_error.as_ptr() == Rc::as_ptr(s)
        }))
    }"""
        api = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        if rust.count(diagnostic) != 1 or api.count(marker) != 1:
            raise ValueError("review generated diagnostics, nil substitution and allocation identity")
        loop = """        if let Some(heap) = &mut self.test_heap
            && matches!(&error, Value::Bytes(s) if s.as_slice() == b"not enough memory")
        {
            heap.handler_outcome = None;
            self.threads.overflow_handler = previous;
            return error;
        }
        let initial = self.native_depth;
        let mut exhausted = true;
        let mut result = super::bytes("error in error handling");
        let mark = self.roots.mark();
        let base = self.debug_state.stack.len();
        self.restore_handler_frames();
        // A suspended protected call already has its original frames live.
        // It still needs somewhere to collect failures during retries.
        let temporary = self.debug_state.failed.is_none();
        if temporary {
            self.debug_state.failed = Some(Vec::new());
        }
        self.roots.value(&handler);
        if let Some(cell) = &slot {
            self.roots.slot(cell);
        }
        let mut current = initial;
        while let Some((depth, overflow)) = next_handler_depth(current) {
            current = depth;
            self.native_depth = depth;
            if overflow {
                let mut text = self.debug_state.overflow_site.take().unwrap_or_default();
                text.extend_from_slice(b"C stack overflow");
                error = Value::bytes(text);
            } else if depth == NATIVE_LIMIT - 1 {
                self.debug_state.overflow_site = None;
            }
            let before = self.debug_state.stack.len();
            let retry = self.debug_state.retry_depth.replace(depth);
            let target = match &slot {
                Some(cell) => cell.borrow().clone(),
                None => handler.clone(),
            };
            let attempt = self.invoke_scoped(target, vec![error], None, true);
            self.debug_state.retry_depth = retry;
            match attempt {
                Ok(results) => {
                    exhausted = false;
                    result = Self::protected_error(super::at(&results, 0));
                    break;
                }
                Err(msg) => {
                    // Root the live cells, not the original argument. The
                    // handler may have overwritten its parameter before failing.
                    if self.debug_state.stack.len() > before
                        && let Some(frame) = self.debug_state.locals.last_mut()
                    {
                        frame.materialize();
                        frame.root_for_hook(&mut self.roots);
                    }
                    // The handler stays live. Restore children above it
                    // before the next attempt observes the stack.
                    self.restore_handler_frames();
                    error = self
                        .pending_error
                        .take()
                        .unwrap_or_else(|| super::bytes(&msg))
                }
            }
        }
        #[cfg(feature = "c-host")]
        {
            self.handler_exhausted = exhausted;
        }
        if let Some(heap) = &mut self.test_heap {
            heap.handler_outcome = Some(exhausted);
        }
        while self.debug_state.stack.len() > base {
            self.debug_state.pop();
        }
        if temporary {
            self.debug_state.failed = None;
        }
        self.roots.restore(mark);
        self.roots.value(&result);
        self.native_depth = initial;
        self.threads.overflow_handler = previous;
        result"""
        if rust.count(entry + loop) != 1:
            raise ValueError("review retry, roots, first result and depth restoration")
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        if debug.count("if result.is_err() && retain_failure {\n            return result;") != 1:
            raise ValueError("review failed handler retention")
        if vm.count("vm.debug_call(f, args, name, retain_failure, retained)") != 1:
            raise ValueError("review handler call forwarding")
    if name == "slot" and module == "gc":
        locals_source = (ROOT / "src/locals.rs").read_text(encoding="utf8")
        bindings = """        for (_, slot) in self.bindings.iter() {
            roots.slot(slot);
        }
        if let Some(values) = &self.extra {
            roots.extra(values);
        }"""
        if locals_source.count(bindings) != 1:
            raise ValueError("review retained local and vararg projections")
        signature = "pub(super) fn slot(&mut self, slot: &Slot)"
        rust = rust.replace(signature + " {", signature + " -> () {")
        methods = re.findall(r"^    pub\(super\) fn slot\(.*?^    \}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError("expected one GC root slot method")
        rust = dedent(methods[0])
    if name == "can_emit_self":
        constant = "const MAX_SHORT_STRING: usize = 40;"
        if constant not in (ROOT / "src/chunk.rs").read_text() or constant not in verus:
            raise ValueError("review SELF key length limit")
        choice = 'if can_emit_self(k, key.len()) {\n                    self.emit(Op::SelfOp, base, receiver, k)?;'
        diagnosis = "!crate::codegen::can_emit_self(index, name.len())"
        if choice not in rust or diagnosis not in (ROOT / "src/diagnostics.rs").read_text():
            raise ValueError("review SELF lowering and method classification")
    if name == "transfer_prefix":
        wire = (ROOT / "c-host/threads.inc").read_text(encoding="utf8")
        host_move = """    fn host_move(&mut self, from: usize, src: &mut Values, to: usize, n: usize) -> Result<()> {
        if from == to || n == 0 {
            return Ok(());
        }
        let start = transfer_prefix(src.len(), n).ok_or("stack underflow")?;
        if !self.threads.has_thread(to) {
            return Err("invalid thread".into());
        }
        let dst = self.host_slots(to);
        dst.try_reserve(n).map_err(|_| "not enough memory")?;
        let mut row = std::mem::take(dst);
        let loaded = if (to != self.threads.current || self.depth == 0)
            && let Some(frame) = self.threads.failed_lua(to)
        {
            Some((frame, frame.load_error_slots(&mut row)))
        } else {
            None
        };
        row.extend(src.drain(start..));
        if let Some((frame, before)) = loaded {
            frame.sync_error_slots(&mut row, &before);
        }
        *self.host_slots(to) = row;
        Ok(())
    }"""
        request = """void lua_xmove(lua_State *from,lua_State *to,int n) {
    if (from==to || !n) return;
    if (owner(from)!=owner(to) || n<0) abort();
    request(from,"xmove",n,to->tid,NULL,0);
}"""
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        entry = """    pub(super) fn host_slots(&mut self, id: usize) -> &mut Values {
        let slots = self.threads.test_slots.entry(id).or_default();
        // coroutine.create puts its function on the new thread. Transfer
        // the dormant value to the editable C stack on first exposure.
        if let Some(State::New(body)) = self.threads.states.get_mut(&id)
            && !matches!(body, Value::Nil)
        {
            slots.insert(0, std::mem::replace(body, Value::Nil));
        }
        slots
    }"""
        if threads.count(entry) != 1:
            raise ValueError("review dormant body placement before stack reservation")
        if (wire.count(request) != 1 or rust.count(host_move) != 1
                or rust.count(".host_move(id, &mut stack.values, count(b)?, count(a)?)") != 1):
            raise ValueError("review xmove suffix, caller parking and failed frame ownership")
        for count in ("results", "b"):
            if rust.count(f"transfer_prefix(s.values.len(), count({count})?)") != 1:
                raise ValueError("review host result and yield transfer boundaries")
        prefix = (
            'slots.extend( s.values[..start] .iter() .map(|value| '
            '(temporary.clone(), Rc::new(RefCell::new(value.clone())))), );'
        )
        if prefix not in " ".join(rust.split()) or rust.count('s.values.split_off(start)') < 2:
            raise ValueError("review hook stack prefix")
        debug = (ROOT / "src/debug.rs").read_text()
        if debug.count("frame.transfer = (base + 1, count);") != 1:
            raise ValueError("review one-based transfer indexes")
    if name == "next_redirect":
        debug = (ROOT / "src/debug.rs").read_text()
        for label, source, signature in (
            ("REDIRECT", rust, "pub(super) fn call_redirect"),
            ("PREFLIGHT", rust, "pub(super) fn check_call_chain"),
            ("SEARCHER", rust, "pub(super) fn rejected_searcher"),
            ("PEER", debug, "fn peer_entry"),
        ):
            block = rf"^    // BEGIN {label}\n(.*?)^    // END {label}$"
            method = rf"^    {re.escape(signature)}\(.*?^    \}}"
            blocks = re.findall(block, verus, re.M | re.S)
            methods = re.findall(method, source, re.M | re.S)
            if len(blocks) != 1 or len(methods) != 1:
                raise ValueError(f"expected one {signature} and one model excerpt")
            excerpt = "\n".join(line.removeprefix("    // ") for line in blocks[0].splitlines())
            if dedent(methods[0]) != excerpt:
                raise ValueError(f"review {signature} lookup, ordering and error precedence")
        order = (
            "self.peer_entry(f, &mut args)?",
            'let exposed = self.transfer_values("call", &mut args)?;',
            "self.dispatch(f, args, !exposed, redirects, caller)",
        )
        if any(debug.count(step) != 1 for step in order) or sorted(order, key=debug.index) != list(order):
            raise ValueError("review callback resolution before transfer hooks")
        vm = (ROOT / "src/vm.rs").read_text()
        for dispatch, invoke in (("Flow", "source_native_tail"), ("bytevm::ByteExit", "call")):
            if not re.search(
                rf"{dispatch}::TailCall\(target, values\)\s+if self\.tail_keeps_caller\(&target\) =>\s*"
                r"\{\s*return self\." + invoke + r"\(target, values\);\s*\}",
                vm,
            ):
                raise ValueError(f"review {dispatch} native caller retention")
        for file, receiver, target, dispatch in (
            ("vm", "f", "target", "f = target;"),
            ("coroutine", "target", "method", "action = ByteExit::TailCall(method, args);"),
        ):
            path = (ROOT / f"src/{file}.rs").read_text()
            lookup = f"let {target} = self.call_redirect(&{receiver}, &mut redirects)?;\n"
            if file == "coroutine":
                lookup = """let method = self.call_redirect(&target, &mut redirects);
#[cfg(feature = "c-host")]
if let Err(message) = &method
    && stack.is_empty()
    && self.debug_state.stack.is_empty()
    && let Some(failure) = &self.threads.peer_failure
    && failure.id == self.threads.current
{
    // No call frame was entered. Keep the entire base,
    // including receivers inserted by earlier redirects.
    let id = failure.id;
    let mut slots = self.threads.peer_prefix.remove(&id).unwrap_or_default();
    // A missing handler inserts nothing. An overlong
    // chain already inserted the final raw handler.
    slots.extend(self.metamethod(&target, "__call"));
    slots.push(target);
    slots.extend(args);
    // No debug_call ran to restore a binary __name.
    let error = if let Some(raw) = self.debug_state.operand_bytes(message) {
        self.diagnostic_value(Value::bytes(raw.into_vec()))
    } else {
        self.generated_diagnostic(message)
    };
    if !self.host_allocation_error(&error) {
        slots.push(error.clone());
    }
    self.pending_error = Some(error);
    self.threads.test_slots.insert(id, slots);
    return Err(message.clone());
}
let method = method?;
"""
                restore = """                let mut slots = if stack.is_empty() {
                    self.threads.test_slots.remove(&id).unwrap_or_default()
                } else {
                    Vec::new()
                };"""
                if path.count(restore) != 1:
                    raise ValueError("review direct resume failure slot restoration")
            transfer = lookup + f"args.insert(0, {receiver});\n{dispatch}\ncontinue;"
            if path.count(indent(transfer, " " * 20)) != 1:
                raise ValueError(f"review {file} receiver insertion and redirect order")
    if name == "fast_placement":
        constant = "pub(crate) const MAX_SHORT_STRING: usize = 40;"
        if constant not in (ROOT / "src/chunk.rs").read_text() or constant not in verus:
            raise ValueError("review short-string fast placement boundary")
        if "fresh.newindex_unknown = self.newindex_unknown;" not in rust:
            raise ValueError("rehash must preserve the negative newindex cache")
    if name == "argument_hint":
        arguments = """    pub(super) fn install_argument(&mut self, position: i64, value: Value) {
        let key = Key::Int(position);
        if self.array.capacity() == 0 && self.unindexed() {
            if self.sparse.is_empty() && position != 1 {
                self.sparse.reserve(1);
            }
            let n = self.sparse.len();
            let index = self.index.get().map(HashMap::capacity);
            if let Some(hint) = argument_hint(n, self.sparse.capacity(), index) {
                debug_assert!(self.sparse_slot(&key).is_none());
                self.index_hint = hint;
                self.newindex_unknown = true;
                self.sparse.push((key, value));
                self.live += 1;
                return;
            }
        }
        self.insert(key, value);
    }"""
        if rust.count(arguments) != 1:
            raise ValueError("review argument index reservation and sequential insertion")
    if name == "field_candidate":
        vm = (ROOT / "src/vm.rs").read_text()
        memory = (ROOT / "src/test_memory.rs").read_text()
        api = (ROOT / "src/host_api.rs").read_text()
        isolate = """    pub(super) fn isolate_globals(&mut self, catalog: usize) {
        TableSlot::force(&self.tables[0]);
        TableSlot::force(&self.tables[catalog]);
        self.tables.swap(0, catalog);
    }"""
        if (memory.count(isolate) != 1 or memory.count("self.isolate_globals(catalog);") != 1
                or api.count("vm.isolate_globals(saved);") != 1):
            raise ValueError("review the identity of the unforced global initializer after isolation")
        # The prefix, installation order and slot reuse guard tie an
        # unopened native field to the ordinary sparse lookup model.
        definition, = re.findall(r"^const fn library\(.*?^\}", vm, re.M | re.S)
        modules = re.findall(r"library!\(\s*(\w+),([^)]*)\);", definition)
        slots = ["Math", "Debug", "StringLib", "Coroutine", "TableLib", "Utf8", "Io", "Os"]
        io = (ROOT / "src/io.rs").read_text(encoding="utf8")
        os_module = (ROOT / "src/os.rs").read_text(encoding="utf8")
        if (io.count("const IO_LIBRARY: &super::Library = super::library(super::Builtin::Io.id()).unwrap();") != 1
                or io.count("table.install_natives(IO_LIBRARY.name.len() + 1, IO_LIBRARY.fields);") != 1
                or os_module.count("const OS_NAMES: &[&str] = super::library(super::Builtin::Os.id()).unwrap().fields;") != 1
                or os_module.count('table.install_natives("os.".len(), OS_NAMES);') != 1):
            raise ValueError("review IO and OS native initializers against their directories")
        if ([slot for slot, _ in modules] != slots
                or definition.count("directory: native_directory(FIELDS, $module.len() + 1),") != 1
                or vm.count("original_libraries: true,") != 1
                or vm.count("table.install_natives(LIBRARY.name.len() + 1, LIBRARY.fields);") != 1
                or vm.count("self.free_tables.pop()") != 1):
            raise ValueError("review deferred module initialization and slot reuse")
        for slot, group in modules:
            _, *fields = re.findall(r'"([^"]+)"', group)
            constants = {"Math": {"pi", "huge", "maxinteger", "mininteger"},
                         "Utf8": {"charpattern"}, "Io": {"stderr", "stdout"}}.get(slot, set())
            if not fields or len(set(fields)) != len(fields) or set(fields) & constants:
                raise ValueError(f"duplicate native field in {slot}")
        if "type Key = KeyRef<'static>;" not in vm:
            raise ValueError("stored table keys must own or borrow static bytes")
        actual = re.findall(r"^enum KeyRef<'a> \{(.*?)^\}", vm, re.M | re.S)
        model = re.findall(r"^    enum Key \{(.*?)^    \}", verus, re.M | re.S)
        if len(actual) != 1 or len(model) != 1:
            raise ValueError("expected one runtime and one modeled key enum")
        schema = actual[0].replace("Bytes(byte_key::ByteKey<'a>)", "Bytes(Seq<u8>)")
        schema = schema.replace("Native(&'static str)", "Native(Seq<u8>)")
        if dedent(schema) != dedent(model[0]):
            raise ValueError("review deferred lookup and normalized key domains")
        meta = (ROOT / "src/meta.rs").read_text()
        byte_key = (ROOT / "src/byte_key.rs").read_text()
        host = (ROOT / "src/host_api.rs").read_text()
        for label, source, pattern in (
            ("ITERATE", rust, r"^    pub\(super\) fn next\(.*?^    \}"),
            ("SUFFIX", rust, r"^    fn entries_from\(.*?^    \}"),
            ("STORED", rust, r"^    pub\(super\) fn stored_entries\(.*?^    \}"),
            ("RANGE", rust, r"^    pub\(super\) fn integer_range\(.*?^    \}"),
            ("RANGE STEPS", (ROOT / "src/table.rs").read_text(), r"^                let mut steps = Vec::new\(\);.*?^                steps\.dedup\(\);.*?^                \}"),
            ("LUA RAWSET", vm, r'^            "rawset" => \{.*?^            \}'),
            ("LUA IPAIRSAUX", vm, r"^    fn native_ipairs_next\(.*?^    \}"),
            ("PRIMITIVE FAILURE", vm, r'^    fn primitive_failure\(.*?^    \}'),
            ("RAW NEXT", vm, r'^    fn raw_next\(.*?^    \}'),
            ("LUA NEXT", vm, r'^            "next" => \{.*?^            \}'),
            ("C NEXT", host, r'^            "next" => \{.*?^            \}'),
            ("BYTE VIEW", byte_key, r"^    (?:pub\(super\) )?fn as_slice\(.*?^    \}"),
            ("BYTE EQUALITY", byte_key, r"^    (?:pub\(super\) )?fn eq\(.*?^    \}"),
            ("BYTE HASH", byte_key, r"^    (?:pub\(super\) )?fn hash<H: Hasher>\(.*?^    \}"),
            ("RETAIN", rust, r"^    (?:pub\(super\) )?fn retain\(.*?^    \}"),
            ("LOOKUP", meta, r"^    (?:pub\(super\) )?fn lookup_op\(.*?^    \}"),
            ("LOOKUP TEXT", meta, r"^    (?:pub\(super\) )?fn lookup_text\(.*?^    \}"),
            ("REGISTER FIELD", (ROOT / "src/bytevm.rs").read_text(),
             r"^                Opcode::Gettabup\n.*?^                \}"),
            ("LOOKUP CHAIN", meta, r"^    (?:pub\(super\) )?fn lookup_chain\(.*?^    \}"),
            ("ASSIGN", meta, r"^    (?:pub\(super\) )?fn assign_op\(.*?^    \}"),
            ("RAW SET", meta, r"^    pub\(super\) fn raw_set\(.*?^    \}"),
            ("ASSIGN SLOT", meta, r"^    (?:pub\(super\) )?fn assign_slot\(.*?^    \}"),
            ("GLOBAL READ", rust, r"^    pub\(super\) fn lookup\(self, target:.*?^    \}"),
            ("GLOBAL VALUE", rust, r"^    fn value\(name: .*?^    \}"),
            ("GLOBAL ARGS", vm, r"^    pub fn set_arg_strings\(.*?^    \}"),
            ("NATIVE CANDIDATE", vm, r"^    fn lookup\(&self, key: &\[u8\]\) -> Option<&\x27static str> \{.*?^    \}"),
            ("NATIVE BUCKET", vm, r"^const fn native_bucket\(.*?^\}"),
            ("NATIVE INDEX", vm, r"^const fn native_directory\(.*?^\}"),
            ("GLOBAL DIRECTORY", rust, r"^static GLOBAL_HINTS: .*?^\};"),
            ("MATH CONSTANTS", vm, r"^fn math_fields\(.*?^\}"),
            ("MATH INSTALL", vm, r"^        fn math_constants\(.*?^        \}"),
            ("NATIVE READ", vm, r"^    fn lookup_field\(.*?^    \}"),
            ("RAW READ", vm, r"^    fn get\(&self, id: usize, key: Value\).*?^    \}"),
            ("RECYCLE", vm, r"^    fn alloc\(.*?^    \}"),
            ("IDENTIFIER", vm, r"^    (?:pub\(super\) )?fn lookup_identifier\(.*?^    \}"),
            ("FAST VACANCY", rust, r"^    (?:pub\(super\) )?fn fast_vacancy\(.*?^    \}"),
            ("CONTIGUOUS", rust, r"^    pub\(super\) fn contiguous_len\(.*?^    \}"),
            ("SPARSE SLOT", rust, r"^    fn sparse_slot<'a>\(.*?^    \}"),
            ("BORDER", vm, r"^    fn len\(&self, id: usize\).*?^    \}"),
            ("BORROWED QUERY", rust, r"^    pub\(super\) fn get_name\(.*?^    \}"),
            ("ARRAY PADDING", rust, r"^    fn pad_array\(.*?^    \}"),
            ("DENSE INSERT", rust, r"^    pub\(super\) fn insert\(.*?(?=^        self.ensure_index\(\);)"),
            ("REMOVE", rust, r"^    pub\(super\) fn remove\(.*?^    \}"),
        ):
            marker = rf"^    // BEGIN {label}\n(.*?)^    // END {label}$"
            blocks = re.findall(marker, verus, re.M | re.S)
            methods = re.findall(pattern, source, re.M | re.S)
            if len(blocks) != 1 or len(methods) != 1:
                raise ValueError(f"{label} needs one runtime body and one model excerpt")
            excerpt = "\n".join(line.removeprefix("    // ") for line in blocks[0].splitlines())
            if dedent(methods[0]).rstrip() != excerpt:
                raise ValueError(f"review {label} against the mixed key model")
    if name == "compact_sparse":
        marker = r"^    // BEGIN SPARSE INSERT\n(.*?)^    // END SPARSE INSERT$"
        blocks = re.findall(marker, verus, re.M | re.S)
        methods = re.findall(r"^    pub\(super\) fn insert\(.*?^    \}", rust, re.M | re.S)
        if len(blocks) != 1 or len(methods) != 1:
            raise ValueError("expected one sparse insertion and one model excerpt")
        excerpt = "".join(line.removeprefix("    // ") for line in blocks[0].splitlines(True))
        if not methods[0].endswith(indent(excerpt, " " * 8) + "    }"):
            raise ValueError("review sparse compaction, insertion and revival against the model")
    if name == "option_length":
        step = """        while n < bytes.len() && bytes[n] != 0
            invariant
                n<=bytes.len(),
                forall |i:int| 0<=i<n ==> #[trigger] bytes@[i]!=0,
            decreases bytes.len()-n,
        {"""
        if verus.count(step) != 1:
            raise ValueError("review C string termination and slice boundaries")
        verus = verus.replace(step, "        while n < bytes.len() && bytes[n] != 0 {")
    if name == "radix_integer":
        step = """        while i < bytes.len()
            invariant
                2<=base<=36, 0<bytes.len(), i<=bytes.len(),
                prefix(bytes@,i as nat,base)==Some(value),
            decreases bytes.len()-i,
        {
            let parsed = radix_step(value, base, bytes[i]);
            proof {
                let n=(i+1) as nat;
                assert((n-1) as nat==i);
                assert(bytes@[n-1]==bytes@[i as int]);
                assert(prefix(bytes@,n,base)==parsed);
                if parsed.is_none() {
                    reject(bytes@,n,bytes@.len(),base);
                }
            }
            value = parsed?;"""
        if (verus.count(step) != 1
                or rust.count("return radix_integer(&bytes[lo..hi], radix, negative).map(Int);") != 1
                or rust.count("if !(2..=36).contains(&radix)") != 1):
            raise ValueError("review explicit-base routing and digit recurrence")
        verus = verus.replace(step, """        while i < bytes.len() {
            value = radix_step(value, base, bytes[i])?;""")
    if name == "ldexp_step":
        schedule = """    let mut n = (exponent as std::ffi::c_int).clamp(-4096, 4096);
    while n != 0 {
        let step = ldexp_step(n);
        x *= f64::from_bits(scale_bits(step));
        n -= step;
    }
    x"""
        if rust.count(schedule) != 1:
            raise ValueError("review the ldexp exponent schedule and scale_bits")
    if name == "numeric_span":
        # Only annotations may differ inside the two trimming scans.
        for annotation in (
            """
            invariant
                lo<=bytes.len(),
                forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
            decreases bytes.len()-lo,
        {""",
            """
            invariant
                lo<=hi<=bytes.len(),
                lo<bytes.len() ==> !space(bytes@[lo as int]),
                forall |i:int| 0<=i<lo ==> space(#[trigger] bytes@[i]),
                forall |i:int| hi<=i<bytes.len() ==> space(#[trigger] bytes@[i]),
            decreases hi-lo,
        {""",
        ):
            if verus.count(annotation) != 1:
                raise ValueError("review numeric string trimming invariants")
            verus = verus.replace(annotation, " {")
        verus = verus.replace("        let ghost start = lo;\n", "")
        verus = verus.replace("        proof { assert(trimmed_at(bytes@,start as int,lo as int,hi as int,negative)); }\n", "")
        if rust.count("let (lo, hi, negative) = numeric_span(bytes);") != 1 or rust.count("str::from_utf8(&bytes[lo..hi]).ok()?") != 1:
            raise ValueError("numeric string conversion must consume the verified range")
    if name == "exponent_digits":
        loop = """        while i < digits.len()
            invariant
                0<digits.len(), i<=digits.len(), valid(digits@,i as nat),
                0<=n, n==clip(decimal(digits@,i as nat)),
            decreases digits.len()-i,
        {"""
        invalid = """                proof { assert(!valid(digits@,digits@.len())); }
"""
        advance = """            proof {
                assert(decimal(digits@,(i+1) as nat)==10*decimal(digits@,i as nat)+digit);
                assert forall |j:int| 0<=j<=i implies 48<=#[trigger] digits@[j]<=57 by {
                    if j<i { assert(48<=digits@[j]<=57); }
                }
            }
"""
        if verus.count(loop) != 1 or verus.count(invalid) != 2 or verus.count(advance) != 1:
            raise ValueError("review exponent scanner induction")
        verus = verus.replace(loop, "        while i < digits.len() {")
        verus = verus.replace(invalid, "").replace(advance, "")
        # Kani checks the machine operations on each side of the
        # arbitrary-length prefix and midpoint arguments.
        for part in (
            """fn binary_exponent(text: &str) -> Option<i64> {
    let digits = text.strip_prefix(['-', '+']).unwrap_or(text);
    exponent_digits(digits.as_bytes(), text.starts_with('-'))
}""",
            """fn hex_mantissa_step(
    value: u64,
    scale: i64,
    sticky: bool,
    point: bool,
    byte: u8,
) -> Option<(u64, i64, bool)> {
    let n = u64::from(digit(byte)?);
    let scale = if point {
        scale.saturating_sub(4)
    } else {
        scale
    };
    if value >> 60 == 0 {
        Some(((value << 4) | n, scale, sticky))
    } else {
        Some((value, scale.saturating_add(4), sticky || n != 0))
    }
}""",
            """    let (mantissa, mut scale) = match raw.split_once(['p', 'P']) {
        Some((m, e)) => (m, binary_exponent(e)?),
        None => (raw, 0),
    };
    let mut point = false;
    let mut seen = false;
    let mut significand = 0_u64;
    let mut sticky = false;
    for byte in mantissa.bytes() {
        if byte == b'.' && !point {
            point = true;
            continue;
        }
        (significand, scale, sticky) = hex_mantissa_step(significand, scale, sticky, point, byte)?;
        seen = true;
    }
    seen.then(|| Token::Float(hex_float(significand, scale, sticky)))""",
            """fn digit(byte: u8) -> Option<u32> {
    char::from(byte).to_digit(16)
}""",
            """    if raw.is_empty() {
        return None;
    }
    if !raw.contains(['.', 'p', 'P']) {""",
            "let n = raw.bytes().try_fold(0_i64, hex_integer_step)?;",
            "Some(value.wrapping_mul(16).wrapping_add(i64::from(digit(byte)?)))",
            "let exponent = scale.saturating_add(i64::from(63 - zeros));",
            "let spacing = (exponent - 52).max(-1074);",
            "let shift = spacing - i128::from(scale);",
            "let increment = down > up || (down == up && (sticky || lower % 2 == 1));",
            "fn hexadecimal_digit_paths_match_widened_accumulation()",
            "fn hexadecimal_rounding_selects_the_nearest_binary64()",
        ):
            if rust.count(part) != 1:
                raise ValueError("review hexadecimal accumulation and rounding correspondence")
    if name == "decimal_integer":
        step = """        while i < digits.len()
            invariant
                digits.len()>0, i<=digits.len(),
                signed_prefix(digits@,i as nat,negative)==Some(value as int),
                if negative { value<=0 } else { value>=0 },
            decreases digits.len()-i,
        {
            let parsed = signed_digit(value, digits[i], negative);
            proof {
                let n=(i+1) as nat;
                assert((n-1) as nat==i);
                assert(digits@[n-1]==digits@[i as int]);
                if parsed.is_none() {
                    assert(signed_prefix(digits@,n,negative).is_none());
                    invalid_stays_invalid(digits@,n,digits@.len(),negative);
                } else {
                    assert(signed_prefix(digits@,n,negative)==Some(parsed.unwrap() as int));
                }
            }
            let next = parsed?;"""
        if verus.count(step) != 1:
            raise ValueError("decimal loop proof annotations or data flow changed")
        verus = verus.replace(step, """        while i < digits.len() {
            let next = signed_digit(value, digits[i], negative)?;""")
        numeric = (ROOT / "src/stdlib.rs").read_text(encoding="utf8")
        route = """        let raw = self.spelling();
        // The integer parser already validates every byte as ASCII.
        if !hex && let Some(n) = decimal_integer(raw, false) {
            return Ok(Token::Int(n));
        }
        let raw = str::from_utf8(raw).map_err(|_| "malformed number")?;
        if hex {
            hex_number(&raw[2..]).ok_or("malformed number")
        } else {
            raw.parse()
                .map(Token::Float)
                .map_err(|_| "malformed number")
        }"""
        if (rust.count(route) != 1
                or numeric.count("decimal_integer(unsigned.as_bytes(), negative)") != 1):
            raise ValueError("decimal integer conversion routing changed")
    if name == "migration_slot":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        stdlib = (ROOT / "src/stdlib.rs").read_text(encoding="utf8")
        byte_key = (ROOT / "src/byte_key.rs").read_text(encoding="utf8")
        actual_keys = re.findall(
            r"^#\[derive\(Clone, Eq, PartialEq, Ord, PartialOrd, Hash\)\]\nenum KeyRef<'a> \{(.*?)^\}",
            vm, re.M | re.S,
        )
        projected_keys = re.findall(r"^enum NormalizedKey \{(.*?)^\}", verus, re.M | re.S)
        if len(actual_keys) != 1 or len(projected_keys) != 1:
            raise ValueError("expected matching concrete and projected migration key variants")
        schema = actual_keys[0].replace("Bytes(byte_key::ByteKey<'a>)", "Bytes(Seq<u8>)")
        schema = schema.replace("Native(&'static str)", "Native(Seq<u8>)")
        if schema != projected_keys[0]:
            raise ValueError("review migration key namespace and payload projection")
        normalize = """    fn new(v: Value) -> Option<Self> {
        Some(match v {
            Value::Nil => return None,
            Value::Float(x) if x.is_nan() => return None,
            Value::Float(x) => match crate::stdlib::exact_int(x) {
                Some(i) => Self::Int(i),
                None => Self::Float(x.to_bits()),
            },
            Value::Bool(x) => Self::Bool(x),
            Value::Int(x) => Self::Int(x),
            Value::Bytes(x) => Self::shared(x),
            Value::Table(x) => Self::Table(x),
            Value::Userdata(x) => Self::Userdata(x),
            Value::Function(x) => Self::Function(x),
            Value::Thread(x) => Self::Thread(x),
            Value::Native(x) => Self::Native(x),
            Value::UpvalueId(x) => Self::UpvalueId(x),
        })
    }"""
        exact_key_integer = """pub(crate) fn exact_int(n: f64) -> Option<i64> {
    ((i64::MIN as f64..-(i64::MIN as f64)).contains(&n) && n.fract() == 0.0).then_some(n as i64)
}"""
        byte_equality = """impl PartialEq for ByteKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}"""
        if (vm.count(normalize) != 1 or stdlib.count(exact_key_integer) != 1
                or byte_key.count(byte_equality) != 1):
            raise ValueError("review normalized numeric keys and borrowed/shared byte equality")
        key_harnesses = (ROOT / "src/key_proofs.rs").read_text(encoding="utf8")
        harness_offset = """    #[cfg(kani)]
    pub(super) fn key_proof_offset(key: &Key) -> Option<usize> {
        Self::offset(key)
    }"""
        harness_route = """    let offset = Key::new(Value::Float(f64::from_bits(bits)))
        .as_ref()
        .and_then(Table::key_proof_offset);
    assert_eq!(offset, expected);"""
        if (rust.count(harness_offset) != 1
                or key_harnesses.count("fn normalized_numeric_keys_select_their_physical_offset()") != 1
                or key_harnesses.count(harness_route) != 1):
            raise ValueError("review the Kani normalization-to-array offset bridge")
        checked_total = '        let total = self.live.checked_add(1).ok_or("table overflow")?;'
        if rust.count("\n" + checked_total + "\n") != 1:
            raise ValueError("review the representable live total for table migration")
        histogram = """        let mut counts = [0usize; usize::BITS as usize];
        let mut record = |k: &Key| {
            if let Some(i) = Self::offset(k).filter(|&i| i < growth::MAX_HINT) {
                record_bucket(&mut counts, growth::bucket(i));
            }
        };
        record(key);
        for (k, v) in &self.sparse {
            if *v != Value::Nil {
                record(k);
            }
        }
        let mut capacity = self.array.capacity();
        let mut sparse = self.sparse.len() - self.holes + 1;
        if counts.iter().any(|&n| n != 0) {
            for (i, v) in self.array.iter().enumerate() {
                if *v != Value::Nil && i < growth::MAX_HINT {
                    record_bucket(&mut counts, growth::bucket(i));
                }
            }
            (capacity, sparse) = growth::select_prefix(&counts, total);
        }
"""
        if rust.count(histogram) != 1:
            raise ValueError("review sparse, pending and array histogram inputs")
        migrate_route = """        sparse = growth::round_slots(sparse, self.holes != 0).ok_or("table overflow")?;
        approve(capacity, sparse)?;
        if capacity == self.array.capacity() && self.holes == 0 && sparse >= self.sparse.len() {
            let additional = sparse - self.sparse.len();
            self.index_mut()
                .try_reserve(additional)
                .map_err(|_| "not enough memory")?;
            self.sparse
                .try_reserve_exact(sparse - self.sparse.len())
                .map_err(|_| "not enough memory")?;
            self.reset_length_hint();
            return Ok(());
        }
        self.migrate(capacity, sparse, Self::reserve)"""
        if rust.count(migrate_route) != 1:
            raise ValueError("review rounded growth hints and the physical migration route")
        reservation = """        let mut fresh = Self::new();
        reserve(&mut fresh, capacity, sparse)?;
        fresh.newindex_unknown = self.newindex_unknown;
        let index = fresh.index.get_mut().expect("reserved index");
        debug_assert!(fresh.array.capacity() >= capacity);
        debug_assert!(fresh.sparse.capacity() >= sparse);
        debug_assert!(index.capacity() >= sparse);
        self.materialize();
        for (k, v) in self
            .array
            .drain(..)
            .enumerate()
            .map(|(i, v)| (Key::Int(growth::slot_key(i)), v))
            .chain(self.sparse.drain(..))
"""
        if rust.count(reservation) != 1:
            raise ValueError("review physical capacity and drain order in retained_reservation")
        lookup = """    pub(super) fn get(&self, key: &Key) -> Option<Value> {
        if self.is_range() {
            return self.contains_key(key).then(|| key.value());
        }
        self.stored(key).cloned()
    }

    fn stored(&self, key: &Key) -> Option<&Value> {
        let entry = Self::offset(key)
            .and_then(|i| self.array.get(i))
            .or_else(|| self.sparse_slot(key).map(|i| &self.sparse[i].1))?;
        (*entry != Value::Nil).then_some(entry)
    }"""
        if rust.count(lookup) != 1:
            raise ValueError("review original and migrated array-first lookup")
        padding = """    fn pad_array(&mut self, size: usize) {
        while self.array.len() < size {
            let key = Key::Int(growth::slot_key(self.array.len()));
            let v = if let Some(slot) = self.sparse_slot(&key) {
                let v = std::mem::replace(&mut self.sparse[slot].1, Value::Nil);
                self.holes += usize::from(v != Value::Nil);
                v
            } else {
                Value::Nil
            };
            self.array.push(v);
        }
    }"""
        index_update = """        if compact_sparse(self.holes, self.sparse.len()) && !index.contains_key(&key) {
            index.clear();
            self.sparse.retain(|(_, v)| *v != Value::Nil);
            index.extend(
                self.sparse
                    .iter()
                    .enumerate()
                    .map(|(i, (k, _))| (k.clone(), i)),
            );
            self.holes = 0;
        }
        let i = *index.entry(key.clone()).or_insert(self.sparse.len());
        if i == self.sparse.len() {
            self.newindex_unknown = true;
            self.sparse.push((key, value));
            self.live += 1;
        } else {
            if self.sparse[i].1 == Value::Nil {
                self.newindex_unknown = true;
                self.live += 1;
                self.holes -= 1;
            }
            self.sparse[i].1 = value;
        }"""
        if any(rust.count(block) != 1 for block in (padding, index_update)):
            raise ValueError("review sparse insertion, compaction and promotion invariants")
        ensure_index = """    fn ensure_index(&mut self) {
        self.index_mut();
        let index = self.index.get_mut().expect("initialized index");
        if !self.sparse.is_empty() && index.is_empty() {
            index.extend(
                self.sparse
                    .iter()
                    .enumerate()
                    .map(|(i, (key, _))| (key.clone(), i)),
            );
            debug_assert_eq!(index.len(), self.sparse.len());
        }
    }"""
        retain = """    pub(super) fn retain(&mut self, mut keep: impl FnMut(&Key, &Value) -> bool) {
        self.materialize();
        for (i, value) in self.array.iter_mut().enumerate() {
            if *value != Value::Nil && !keep(&Key::Int(growth::slot_key(i)), value) {
                self.live -= 1;
                *value = Value::Nil;
            }
        }
        for (key, value) in &mut self.sparse {
            if *value != Value::Nil && !keep(key, value) {
                self.holes += 1;
                self.live -= 1;
                *value = Value::Nil;
            }
        }
    }"""
        if any(rust.count(block) != 1 for block in (ensure_index, retain)):
            raise ValueError("review bootstrap indexing and retain invariants")
        range_condition = """    pub(super) fn is_range(&self) -> bool {
        self.live != 0 && self.array.is_empty() && self.sparse.is_empty()
    }"""
        materialize = """    fn materialize(&mut self) {
        if self.is_range() {
            debug_assert!(self.live <= self.array.capacity());
            self.array.extend((1..=self.live as i64).map(Value::Int));
        }
    }"""
        offset_and_contains = """    fn offset(key: &Key) -> Option<usize> {
        let Key::Int(n) = key else { return None };
        growth::array_offset(*n)
    }

    pub(super) fn contains_key(&self, key: &Key) -> bool {
        if self.live == 0 {
            return false;
        }
        if self.is_range() {
            return Self::offset(key).is_some_and(|i| i < self.live);
        }
        self.stored(key).is_some()
    }"""
        if any(rust.count(block) != 1 for block in (
            range_condition, materialize, offset_and_contains
        )):
            raise ValueError("review range lookup and materialization before table migration")
        signature = "fn record_bucket(counts: &mut [usize], slot: usize)"
        start = rust.index(signature)
        body = rust[start:].split("\n}", 1)[0].split("{\n", 1)[1]
        update = "// BEGIN BUCKET\n" + indent(body, "    ") + "\n        // END BUCKET"
        if rust.count(signature) != 1 or verus.count(signature) != 1 or verus.count(update) != 1:
            raise ValueError("record_bucket mismatch between storage and migration")
        marker = r"^// BEGIN MIGRATION\n(.*?)^// END MIGRATION$"
        blocks = re.findall(marker, verus, re.M | re.S)
        methods = re.findall(r"^    fn migrate\(.*?^    \}", rust, re.M | re.S)
        if len(blocks) != 1 or len(methods) != 1:
            raise ValueError("expected one migration loop and one model excerpt")
        excerpt = "".join(line.removeprefix("// ") for line in blocks[0].splitlines(True))
        if methods[0].count(indent(excerpt, " " * 12)) != 1:
            raise ValueError("review table layout model against migration loop")
        publication = """        debug_assert_eq!(fresh.live, self.live);
        *self = fresh;
        Ok(())"""
        if methods[0].count(publication) != 1:
            raise ValueError("review publication of migrated table")
    if model == "bitmap":
        objects = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        enum = r"^pub\(super\) enum Object \{\n.*?^\}$"
        definitions = re.findall(enum, objects, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Object variants mismatch")
    if name == "weak_mode":
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        for kind in ("Key", "Value"):
            variant = rf"^(?:pub )?enum {kind} \{{\n(.*?)^\}}$"
            concrete = variant
            if kind == "Key":
                # Lookups may borrow a shorter-lived key. The map and GC
                # keep the static specialization with the same variants.
                if vm.count("type Key = KeyRef<'static>;") != 1:
                    raise ValueError("expected owned or static stored keys")
                concrete = variant.replace("enum Key ", "enum KeyRef<'a> ")
            actual = re.findall(concrete, vm, re.M | re.S)
            if len(actual) != 1:
                raise ValueError(f"expected one {kind} definition")
            scalar = r"^    (Bool|Int|Float|Bytes|Native|UpvalueId)\(.*\),$"
            erased = re.sub(scalar, r"    \1,", actual[0], flags=re.M)
            if [erased] != re.findall(variant, verus, re.M | re.S):
                raise ValueError(f"review managed endpoints in {kind}")
            namepart = kind.lower()
            method = rf"^    fn from_{namepart}\({namepart}: &{kind}\) -> "
            rust_fn = method + r"Option<Self> \{\n(.*?)^    \}$"
            proof_fn = method + r"\(out:Option<Self>\)\n        ensures [^\n]+\n    \{\n(.*?)^    \}$"
            bodies = re.findall(rust_fn, objects, re.M | re.S)
            if len(bodies) != 1 or bodies != re.findall(proof_fn, verus, re.M | re.S):
                raise ValueError(f"object projection mismatch for {kind}")
    if name == "entry_edges":
        enum = r"^pub\(super\) enum Target \{\n.*?^\}$"
        definitions = re.findall(enum, rust, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Target variants mismatch")
    if name == "batch":
        enum = r"^enum Update \{\n.*?^\}$"
        definitions = re.findall(enum, rust, re.M | re.S)
        if len(definitions) != 1 or definitions != re.findall(enum, verus, re.M | re.S):
            raise ValueError("Update variants mismatch")
        update_slot = """fn update_integer(slot: &Slot, update: impl FnOnce(i64) -> i64) -> Option<()> {
    let mut slot = slot.borrow_mut();
    let Int(value) = &mut *slot else {
        return None;
    };
    *value = update(*value);
    Some(())
}

fn publish_integer(cell: &Slot, value: i64) {
    let mut slot = cell.borrow_mut();
    if let Int(current) = &mut *slot {
        *current = value;
    } else {
        drop(slot);
        cell.replace(Int(value));
    }
}"""
        read_controls = """    let counter = r.reg(a)?;
    let index = r.reg(a + 2)?;
    let (Some(rem), Some(step), Some(mut x)) =
        (integer(counter), integer(r.reg(a + 1)?), integer(index))
    else {
        return Ok(());
    };"""
        updates = """            Plan::Write(dst, op, effect) => {
                let slot = r.reg(*dst)?;
                update_integer(slot, |value| op.batch(value, x, step, n))
                    .ok_or("invalid loop accumulator")?;
                if let Some((slot, delta)) = effect {
                    update_integer(slot, |value| value.wrapping_add(n.wrapping_mul(*delta)))
                        .ok_or("invalid loop upvalue")?;
                }
            }"""
        publish_controls = """        x = x.wrapping_add(step.wrapping_mul(n));
        count -= n as u64;
        publish_integer(counter, count as i64);
        publish_integer(index, x);
    }"""
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        if (any(rust.count(block) != 1 for block in
                (update_slot, read_controls, updates, publish_controls))
                or bytevm.count('self.regs.get(n).ok_or_else(|| "invalid register".into())') != 1
                or bytevm.count("self.reg(n)?.replace(v);") != 1
                or not rust.index(read_controls) < rust.index(updates) < rust.index(publish_controls)):
            raise ValueError("review in-place register updates and failure ordering")
    if name == "pause_hook":
        meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
        for record in ("enum Destination", "enum Pause", "struct Suspension", "enum Step",
                       "enum ByteExit", "enum Operation"):
            source = meta if record == "enum Operation" else rust
            pattern = rf"^(?:pub\(super\) )?{record} \{{\n.*?^\}}$"
            definitions = re.findall(pattern, source, re.M | re.S)
            if len(definitions) != 1 or definitions != re.findall(pattern, verus, re.M | re.S):
                raise ValueError(f"continuation {record} mismatch")
    if name == "set_host_hook":
        signature = "fn set_host_hook(&mut self, token: i64, mask: u8, count: i32)"
        rust = rust.replace("pub(super) " + signature + " {", signature + " -> () {")
    if name == "defer_value":
        rust = rust.replace("key: K, value: K) {", "key: K, value: K) -> () {")
    if name == "finish_mark":
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        records = """    pub(super) fn has_thread_records(&self) -> bool {
        !self.states.is_empty()
    }"""
        if threads.count(records) != 1:
            raise ValueError("review string loop exclusion for recorded threads")
        stable = """    pub(super) fn string_loop_checkpoint(&mut self, stable: bool) -> bool {
        if !stable {
            let c = &self.collector;
            let may_finalize =
                self.finalizers.order.iter().any(|&id| {
                    id != self.stdout_id && !self.readers.roots().any(|root| root == id)
                });
            if self.finalizers.busy
                || !self.finalizers.deferred.is_empty()
                || may_finalize
                || c.observations.is_some()
                || !c.work.is_empty()
                || c.mode != Mode::Generational
                || !c.major
                || !self.callbacks.is_empty()
                || self.threads.has_thread_records()
            {
                return false;
            }
            let mode = Key::literal(b"__mode");
            if self.metatables.values().any(|&id| {
                matches!(self.tables[id].get(&mode), Some(Value::Bytes(v))
                    if v.contains(&b'k') || v.contains(&b'v'))
            }) {
                return false;
            }
            self.gc_step(0);
            return self.collector.work.is_empty();
        }
        let c = &mut self.collector;
        c.debt = 0;
        c.finish_mark(false, !c.major, c.old.len());
        true
    }"""
        # Spell out the two read-only arguments before borrowing c mutably.
        body = """        // START RUST
        c.debt = 0;
        let minor = !c.major;
        let live = c.old.len();
        c.finish_mark(false, minor, live);
        true
        // END RUST"""
        code = re.sub(r"(?m)^ *//[^\n]*\n", "", rust)
        caller = (ROOT / "src/string_call.rs").read_text(encoding="utf8")
        decision = """            drop(value);
            if !vm.string_loop_checkpoint(stable) {
                return Ok(false);
            }
            stable = true;"""
        if (code.count(stable) != 1 or verus.count(body) != 1 or caller.count(decision) != 1
                or re.findall(r"\bstable\s*=\s*([^;]+);", caller) != ["false", "true"]):
            raise ValueError("stable string-loop checkpoint changed")
        signature = "fn finish_mark(&mut self, full: bool, minor: bool, live: usize)"
        rust = rust.replace(signature + " {", signature + " -> () {")
    if name == "charge":
        # The other charge method belongs to the string accounting helper.
        signature = "pub(super) fn charge(&mut self, bytes: usize) {"
        if rust.count(signature) != 1 or signature not in rust.split("impl Collector {", 1)[-1]:
            raise ValueError("review collector debt method")
        start = rust.index(signature)
        rust = dedent(rust[start - 4:rust.index("\n    }", start) + 6])
        rust = rust.replace(signature, "fn charge(&mut self, bytes: usize) -> () {")
    if name == "identity":
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        registration = """                if self.peer.is_some() {
                    self.host_register_thread(id)?;
                }
                if let Value::Function(f) = result {
                    self.register_wrapper(f, id)?;
                }
                self.threads.states.insert(id, State::New(target));"""
        accepted = """        if accepted == 0 {
            let message = Rc::new(b"not enough memory".to_vec());
            self.mark_allocation_error(&message);
            return self.raise(Bytes(message)).map(|_| ());
        }
        self.peer.as_mut().unwrap().thread_handles.insert(id);"""
        refused = """        let wire = peer.identity(object)?;
        if !Self::host_approve(status, wire, layout)? {
            peer.identities.remove(&object);
            return self.host_quota_error();
        }"""
        cleanup = """            let handles = &mut peer.thread_handles;
            let dead = handles.extract_if(|id| !self.threads.has_thread(*id));
            for id in dead {
                peer.closing.remove(&id);
                peer.stack_bytes.remove(&id);
                send(Reply::ReleaseThread, id as i64, &[])?;
            }"""
        if (threads.count(registration) != 1 or threads.count("id == 0 || self.states.contains_key(&id)") != 1
                or rust.count(accepted) != 1 or rust.count(refused) != 1 or rust.count(cleanup) != 1):
            raise ValueError("review wrapper constructor order, refusal and child handle drain")
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        registration = """                if self.peer.is_some() {
                    self.host_register_thread(id)?;
                }
                if let Value::Function(f) = result {
                    self.register_wrapper(f, id)?;
                }
                self.threads.states.insert(id, State::New(target));"""
        accepted = """        if accepted == 0 {
            let message = Rc::new(b"not enough memory".to_vec());
            self.mark_allocation_error(&message);
            return self.raise(Bytes(message)).map(|_| ());
        }
        self.peer.as_mut().unwrap().thread_handles.insert(id);"""
        refused = """        let wire = peer.identity(object)?;
        if !Self::host_approve(status, wire, layout)? {
            peer.identities.remove(&object);
            return self.host_quota_error();
        }"""
        cleanup = """            let handles = &mut peer.thread_handles;
            let dead = handles.extract_if(|id| !self.threads.has_thread(*id));
            for id in dead {
                peer.closing.remove(&id);
                peer.stack_bytes.remove(&id);
                send(Reply::ReleaseThread, id as i64, &[])?;
            }"""
        if (threads.count(registration) != 1 or threads.count("id == 0 || self.states.contains_key(&id)") != 1
                or rust.count(accepted) != 1 or rust.count(refused) != 1 or rust.count(cleanup) != 1):
            raise ValueError("review wrapper constructor order, refusal and child handle drain")
        threads = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        registration = """                if self.peer.is_some() {
                    self.host_register_thread(id)?;
                }
                if let Value::Function(f) = result {
                    self.register_wrapper(f, id)?;
                }
                self.threads.states.insert(id, State::New(target));"""
        accepted = """        if accepted == 0 {
            let message = Rc::new(b"not enough memory".to_vec());
            self.mark_allocation_error(&message);
            return self.raise(Bytes(message)).map(|_| ());
        }
        self.peer.as_mut().unwrap().thread_handles.insert(id);"""
        refused = """        let wire = peer.identity(object)?;
        if !Self::host_approve(status, wire, layout)? {
            peer.identities.remove(&object);
            return self.host_quota_error();
        }"""
        cleanup = """            let handles = &mut peer.thread_handles;
            let dead = handles.extract_if(|id| !self.threads.has_thread(*id));
            for id in dead {
                peer.closing.remove(&id);
                peer.stack_bytes.remove(&id);
                send(Reply::ReleaseThread, id as i64, &[])?;
            }"""
        if (threads.count(registration) != 1 or threads.count("id == 0 || self.states.contains_key(&id)") != 1
                or rust.count(accepted) != 1 or rust.count(refused) != 1 or rust.count(cleanup) != 1):
            raise ValueError("review wrapper constructor order, refusal and child handle drain")
        client = (ROOT / "c-host/client.c").read_text(encoding="utf8")
        bounds = (ROOT / "c-host/bounds.h").read_text(encoding="utf8")
        slot = """static Identity **identity_slot(lua_State *L, int64_t id) {
    if (id < 3) abort();
    Identity **slot=&shared(L)->identities[id % HOST_BUCKETS];
    while (*slot && (*slot)->id != id && (*slot)->id != -id) slot=&(*slot)->next;
    return slot;
}"""
        release = """static void release_identity(lua_State *L, Identity **slot) {
    Identity *node=*slot;
    if (!node) return;  /* client allocation was rejected */
    *slot=node->next;"""
        delivery = """            for id in peer.released_identities.drain(..) {
                send(Reply::ReleaseIdentity, id, &[])?;
            }"""
        receipt = """        if (status == LX_RELEASE_IDENTITY && !n) {
            release_identity(L,identity_slot(L,value));
            continue;
        }"""
        refused = """        let wire = peer.identity(object)?;
        if !Self::host_approve(status, wire, layout)? {
            peer.identities.remove(&object);
            return self.host_quota_error();
        }"""
        if rust.count(refused) != 1:
            raise ValueError("review refused constructor identity withdrawal")
        if (bounds.count("enum { HOST_BUCKETS=8 };") != 1 or client.count(slot) != 1
                or client.count(release) != 1 or client.count(receipt) != 1
                or rust.count(delivery) != 1 or verus.count("if wire%8==current%8 {") != 1):
            raise ValueError("review signed identity lookup, unlink or release delivery")
        forget = """    pub(super) fn forget_identity(&mut self, object: super::gc::Object) {
        if let super::gc::Object::Table(id) = object
            && let Some(hidden) = self.templates.get_mut(id)
        {
            *hidden = false;
        }
        if let Some(id) = self.identities.remove(&object) {
            self.released_identities.push(id);
        }
    }"""
        retire = forget[forget.index("        if let Some(id) = self.identities.remove"):]
        fields = ("identities: std::collections::BTreeMap<super::gc::Object, i64>,",
                  "next_identity: i64,", "released_identities: Vec<i64>,",
                  "(super::gc::Object::Table(vm.registry), 3),",
                  "(super::gc::Object::Table(0), 4),", "next_identity: 4,")
        if (rust.count(forget) != 1 or verus.count(retire) != 1
                or any(rust.count(field) != 1 for field in fields)):
            raise ValueError("review C identity publication, initial numbering and release queue")
        rust = rust.replace("fn identity(&mut self, object: super::gc::Object)",
                            "fn identity(&mut self, object: K)")
    if name == "forget_wrapper":
        host = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        wrapper = """        self.host_register_object(super::gc::Object::Function(function), [1, 1])?;
        self.callbacks.insert(function, Callback::Peer(handle));
        self.callback_slots
            .insert(function, vec![Rc::new(RefCell::new(state))]);"""
        enter = """        let slot = cells.first().ok_or("missing wrapped coroutine")?;
        let Thread(id) = slot.borrow().clone() else {
            return Err("thread expected".into());
        };
        if let Some(caller) = caller {
            self.transfer_resume(id, caller);
        }
        self.resume_wrapped_from(id, args, Some(cells))"""
        active = """        self.roots.value(&Value::Thread(id));
        self.activate_stack(&mut stack);
        let depth = self.threads.yield_depth.replace(self.depth + 1);"""
        if (host.count("self.capture_native(function, WRAP_ENTRY, Thread(thread))") != 1
                or host.count("self.call_host_wrapper(&slots, args, Some(caller))") != 1
                or host.count("self.call_host_wrapper(&s.upvalues, s.values.clone(), None)?") != 1
                or host.count(wrapper) != 1 or host.count(enter) != 1 or rust.count(active) != 1
                or rust.count("return self.host_wrapper(function, thread);") != 1):
            raise ValueError("review native wrapper registration and active thread roots")
        rust = rust.replace("fn forget_wrapper(&mut self, id: usize) {",
                            "fn forget_wrapper(&mut self, id: usize) -> () {")
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        fields = ("metatables: std::cell::LazyCell<HashMap<usize, usize>>,", "callbacks: DeferredMap<usize, Callback>,",
                  "callback_slots: DeferredMap<usize, Vec<Slot>>,", "api_closures: DeferredMap<usize, bool>,",
                  "byte_functions: DeferredMap<usize, Rc<bytevm::ByteFn>>,")
        if ("wrappers: DeferredMap<usize, usize>," not in rust
                or any(vm.count(field) != 1 for field in fields)):
            raise ValueError("review sweep metadata projection")
        gc = (ROOT / "src/gc.rs").read_text(encoding="utf8")
        header = "let mut bytes = (self.tables.len() - self.free_tables.len()) as u128 * 48;"
        replace_header = """                for (id, table) in self.tables.iter().enumerate() {
                    // Private library templates belong to the adapter.
                    // Sweeping a slot clears its flag before arena reuse.
                    #[cfg(feature = "c-host")]
                    if let Some(peer) = &self.peer
                        && peer.templates.get(id) == Some(&true)
                    {
                        bytes -= 48;
                        continue;
                    }
                    if let Some(payload) = self.test_userdata_len(id) {
                        let slots = self.test_user_slots(id).unwrap_or(0);
                        // Replace the placeholder table header and exclude
                        // its storage, but still visit strings in user values.
                        bytes = bytes - 48 + userdata_bytes(payload, slots);
                    } else {
                        bytes += table.guest_storage_bytes();
                    }"""
        storage = (ROOT / "src/storage.rs").read_text(encoding="utf8")
        capacity = "guest_storage(self.array.capacity(), self.sparse.capacity())"
        strings = """                    for (key, value) in table.stored_entries() {
                        if let Key::Bytes(s) = key {
                            bytes += strings.charge(s);
                        }
                        if let Value::Bytes(s) = value {
                            bytes += strings.charge(super::ByteKey::Shared(s.clone()));
                        }
                    }
                }"""
        control = (ROOT / "src/host_control.rs").read_text(encoding="utf8")
        reply = "Float(v) => super::super::gc::count_result(v, a == 4),"
        visitor = """    // Both the C string lifetime pass and the guest census need
    // the current contents of cells, including parked activations.
    pub(super) fn visit_frame_values(&self, mut visit: impl FnMut(&Value)) {
        self.roots.visit_values(&mut visit);
        self.threads.visit_values(&mut visit);
        for f in self.byte_functions.values() {
            for slot in &f.upvalues {
                visit(&slot.borrow());
            }
        }
        for closure in self.functions.iter().flatten() {
            for slot in closure.locals.values() {
                visit(&slot.borrow());
            }
        }
        for slot in self.callback_slots.values().flatten() {
            visit(&slot.borrow());
        }
        if let Some(error) = &self.pending_error {
            visit(error);
        }
    }"""
        occurrence = """                self.visit_frame_values(|value| {
                    if let Value::Bytes(text) = value
                        && !fixed_host_string(text)
                    {
                        bytes += strings.charge(super::ByteKey::Shared(text.clone()));
                    }
                });"""
        lifetime_scan = (ROOT / "src/host_strings.rs").read_text(encoding="utf8")
        if (gc.count(visitor) != 1 or gc.count(occurrence) != 1
                or lifetime_scan.count("vm.visit_frame_values(value);") != 1):
            raise ValueError("review shared frame and captured string scan")
        if (gc.count(strings) != 1 or gc.count("return Ok(Value::Float(guest_kib(bytes)));") != 1
                or control.count(reply) != 1):
            raise ValueError("review table string occurrences and count conversion")
        if gc.count(header) != 1 or gc.count(replace_header) != 1 or storage.count(capacity) != 1:
            raise ValueError("review template and userdata table header deductions")
        sweep = gc.split("    fn sweep_objects(&mut self,", 1)[1].split("\n    }", 1)[0]
        detach = verus.split("    fn detach(&mut self,obj:Object)", 1)[1].split("\n    }", 1)[0]
        pattern = (r"(?m)^ *(Object::(?:Table|Function)\(id\) => \{|"
                   r"self\.(?:metatables|callbacks|callback_slots|api_closures|byte_functions|joined|threads|readers)"
                   r"\.(?:remove|forget_wrapper)\(&?id\);)$")
        clear = """                forget_template(&mut self.templates,id);
                self.metatables.remove(&id);
                self.users.forget(id);
                self.readers.remove(id);"""
        peer = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        initial = """            templates: (0..vm.tables.len())
                .map(|id| id != 0 && id != vm.registry)
                .collect(),"""
        memory = (ROOT / "src/test_memory.rs").read_text(encoding="utf8")
        lifetime = (ROOT / "src/host_lifetime.rs").read_text(encoding="utf8")
        layout = """    pub(super) fn test_userdata_len(&self, id: usize) -> Option<usize> {
        #[cfg(feature = "c-host")]
        if let Some(obj) = self.peer.as_ref().and_then(|p| p.objects.get(&id)) {
            return Some(obj.1);
        }
        Some(self.test_heap.as_ref()?.userdata.get(&id)?.0.len())
    }

    pub(super) fn test_user_slots(&self, id: usize) -> Option<usize> {
        #[cfg(feature = "c-host")]
        if let Some(obj) = self.peer.as_ref().and_then(|p| p.objects.get(&id)) {
            return Some(obj.2);
        }
        Some(self.test_heap.as_ref()?.userdata.get(&id)?.1)
    }"""
        if (memory.count(layout) != 1 or memory.count("self.userdata.remove(&id);") != 1
                or lifetime.count("Kind::Userdata => self.0,") != 1
                or peer.count("objects: std::collections::HashMap<usize, (Handle, usize, usize)>,") != 1):
            raise ValueError("review userdata priority, removal or wire projection")
        if (detach.count(clear) != 1 or peer.count(initial) != 1
                or peer.count("templates: Vec<bool>,") != 1):
            raise ValueError("review initial template visibility or clearing order")
        sweep = sweep.replace("self.upvalue_ids.joined.remove(&id);", "self.joined.remove(&id);")
        actual = re.findall(pattern, sweep)
        if len(actual) != 10 or actual != re.findall(pattern, detach):
            raise ValueError("review metadata detach dispatch and order")
        release = verus.split("fn release_payload<K,C,S,F>", 1)[1].split("\n}", 1)[0]
        table = """            sizes.set(id,0);
            metadata.detach(obj);
            tables.push(id);"""
        function = """            closures.set(id,None);
            metadata.detach(obj);
            functions.push(id);"""
        if release.count(table) != 1 or release.count(function) != 1:
            raise ValueError("review cleanup before free list publication")
    if model == "host_switch" and name in ("test_count", "has_thread"):
        rust = rust.replace(f"pub(super) fn {name}(", f"fn {name}(")
    if name == "is_yieldable":
        observe = "Value::Bool(self.threads.is_yieldable(id, self.depth))"
        if rust.count(observe) != 1:
            raise ValueError("review thread ID and native yield depth")
    if model == "host_switch" and name in ("switch", "enter"):
        # The verifier's exchange uses a checked swap and returns the
        # displaced value. Do not change other calls to mem::replace.
        for site in ("&mut self.current, id", "state, next",
                     "&mut state.parked_nonyieldable, blocked"):
            if rust.count(f"std::mem::replace({site})") != 1:
                raise ValueError("review debug state replacement")
            rust = rust.replace(f"std::mem::replace({site})", f"exchange({site})")
    if name == "switch":
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        default = "self.debug.remove(&id).unwrap_or_default()"
        projection = "self.debug.remove(&id).unwrap_or(DebugState{payload:0,parked_nonyieldable:false})"
        if (debug.count("#[derive(Default)]\npub(super) struct DebugState {") != 1
                or debug.count("pub(super) parked_nonyieldable: bool,") != 1
                or rust.count(default) != 1):
            raise ValueError("review default debug state and parked yield boundary")
        rust = rust.replace(default, projection)
    if name == "leave":
        # Verus binds the tuple after the contracts.
        signature = "fn leave(&mut self, (id, previous): (usize, bool), state: &mut super::debug::DebugState) {"
        lowered = "fn leave(&mut self, saved: (usize, bool), state: &mut super::debug::DebugState) -> () {"
        if rust.count(signature) != 1 or verus.count("let (id,previous)=saved;\n        // START RUST") != 1:
            raise ValueError("review saved caller identity and flag destructuring")
        rust = rust.replace(signature, lowered)
    if name == "truncate":
        restore_slots = """    fn materialize_spill(&mut self) {
        if self.spill_extent != 0 {
            let regs = Rc::make_mut(&mut self.regs);
            let end = regs.len() + self.spill_extent;
            let spill = std::mem::take(&mut self.spill);
            regs.resize_with(regs.len() + spill.holes, || slot(Value::Nil));
            regs.extend(spill.buffer.into_iter().skip(spill.prefix).map(slot));
            regs.resize_with(end, || slot(Value::Nil));
            self.spill_extent = 0;
        }
    }"""
        if rust.count(restore_slots) != 1:
            raise ValueError("review spill extent and hook visibility after CALL")
        rust = rust.replace("fn truncate(&mut self, len: usize) {",
                            "fn truncate(&mut self, len: usize) -> () {")
    if model == "frame" and name in ("mark", "frame", "restore"):
        # The projection models the c-host-enabled branch.
        field = r'^([ ]*)#\[cfg\(feature = "c-host"\)\]\n(?=\1(?:self\.)?host_stacks)'
        rust = re.sub(field, "", rust, flags=re.M)
    if name == "restore":
        rust = rust.replace("fn restore(&mut self, mark: Mark) {",
                            "fn restore(&mut self, mark: Mark) -> () {")
    if name == "value":
        # Inputs are retained through evaluation and the entry hook.
        # Only a caller-owned register copy may become a dead temporary.
        bytevm = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
        coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
        temporary = """    pub(super) fn temporary(&self, mark: Mark, index: usize, cell: &Slot) -> bool {
        Rc::strong_count(cell) == 2
            && mark
                .slots
                .checked_add(index)
                .and_then(|i| self.slots.get(i))
                .is_some_and(|root| Rc::ptr_eq(root, cell))
    }"""
        transfer = """        let caller = self.roots.mark();
        self.roots.value(&callee);
        self.roots.values(&args);
        let result = self.invoke_evaluated(callee, args, None, caller);
        self.roots.restore(caller);
        result"""
        if (rust.count(temporary) != 1 or bytevm.count(transfer) != 1
                or bytevm.count(".invoke_evaluated(") != 1
                or bytevm.count(".enumerate().skip(first).take(args.len())") != 1
                or bytevm.count("let first = *a + 1;") != 1
                or bytevm.count("|| !vm.roots.temporary(mark, i, cell)\n            {\n                continue;") != 1
                or bytevm.count("if !moved && !self.direct_lua_call(vm, *a, target) {\n                return false;\n            }\n            cell.replace(Value::Nil);") != 1
                or bytevm.count("if name.is_some() || !frame.release_arguments(self, &callee, &args)") != 1
                or bytevm.count("native_tail_return(&self.function.proto.code, self.pc, a)") != 1
                or bytevm.count("self.invoke_transferred(callee, args)") != 1
                or coroutine.count("caller.release_arguments(self, &Value::Native(name), &args);") != 1
                or coroutine.count("caller.release_arguments(self, &target, &args);") != 3
                or coroutine.count("&& caller.release_arguments(self, &target, &args)") != 1
                or coroutine.count("self.invoke_transferred(target.clone(), args)") != 1
                or coroutine.count("self.roots.restore(caller);\n            self.roots.value(&Value::Thread(id));") != 1):
            raise ValueError("review direct callee argument handoff and private register ownership")
        # The source expression boundary retains the original operands.
        # Host calls and protected handlers still need invoke_scoped.
        vm = (ROOT / "src/vm.rs").read_text(encoding="utf8")
        protected_library_scope = """        let outcome = if let Some(error) = overflow {
            Err(error.into())
        } else if let Some(caller) = caller {
            self.roots.restore(*caller);
            // No guest code runs on success until the return hook
            // installs editable result cells.
            // A Lua protection boundary can move deeper guest calls onto
            // the heap. A new library callback must still stay synchronous.
            let outer = self.protected_library_depth;
            self.protected_library_depth = self.library_dispatches;
            let result = self.invoke_transferred(first, arguments);
            self.protected_library_depth = outer;
            result
        } else {
            self.call(first, arguments)
        };"""
        if (vm.count('"pcall" | "xpcall" => self.native_protected(name, args, caller, None),') != 1
                or vm.count("            library_heap_active: false,") != 1
                or vm.count(protected_library_scope) != 1
                or vm.count("self.debug_state.retain_native(args.iter().take(2).cloned());") != 1
                or vm.count("self.source_native_tail(") != 2
                or vm.count("locals.root_for_hook(&mut self.roots);\n        }\n        let outcome = self.invoke_transferred(target, args);") != 1
                or vm.count("self.transfer_resume(") != 2
                or vm.count("self.native_at(name, args, Some(&caller))") != 1):
            raise ValueError("review protected argument handoff and xpcall slots")
        staged = """    fn fixed_list(&mut self, env: &Env, exprs: &[Expr], count: usize) -> Result<Values> {
        let Some((last @ Expr::Vararg, prefix)) = exprs.split_last() else {
            return self.list(env, exprs);
        };
        let wanted = Some(vararg_width(count, prefix.len()));
        if prefix.is_empty() {
            return self.eval_width(env, last, wanted);
        }
        let mut out = Vec::with_capacity(count.max(prefix.len()));
        let base = self.roots.mark();
        for expr in prefix {
            let value = self.scalar_argument(env, expr, None, &mut out, base)?;
            out.push(value);
        }
        out.extend(self.eval_width(env, last, wanted)?);
        Ok(out)
    }

    // A nested call can inspect or replace the target, receiver and any
    // earlier arguments. Store them once, in register order, in the
    // thread's reusable operand stack. Only the editable copies stay live.
    fn stage_operands(
        &mut self,
        target: Option<&mut Value>,
        values: &mut [Value],
        base: gc::Mark,
    ) -> usize {
        let depth = self.debug_state.stack.len();
        let slots = &mut self.debug_state.operands;
        let start = slots.len();
        for value in target.into_iter().chain(values) {
            slots.push((depth, std::mem::replace(value, Value::Nil)));
        }
        self.roots.restore(base);
        start
    }

    fn restore_operands(&mut self, start: usize, target: Option<&mut Value>, values: &mut [Value]) {
        let saved = self.debug_state.operands.drain(start..);
        for (slot, (_, value)) in target.into_iter().chain(values).zip(saved) {
            self.roots.value(&value);
            *slot = value;
        }
    }

    #[cold]
    fn capture_operands(&mut self) {
        if self.debug_state.failed.is_some() && self.captures_failures() {
            let state = &mut self.debug_state;
            if let Some(frame) = state.locals.last_mut() {
                frame.preserve_operands(&state.operands, state.stack.len());
            }
        }
    }

    fn nested_argument(
        &mut self,
        env: &Env,
        expr: &Expr,
        mut target: Option<&mut Value>,
        earlier: &mut [Value],
        base: gc::Mark,
    ) -> Result<Values> {
        let start = self.stage_operands(target.as_deref_mut(), earlier, base);
        let event = if self.debug_state.hook_enabled
            && let Expr::Call(_, _, line) | Expr::Method(_, _, _, line) = expr
        {
            self.expression_hook(*line)
        } else {
            Ok(())
        };
        let result = event.and_then(|()| self.eval(env, expr));
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, target, earlier);
        result
    }

    // A line hook can read or rewrite every operand already evaluated.
    // Restore the prefix even when the hook throws.
    fn operand_line(
        &mut self,
        line: u32,
        mut target: Option<&mut Value>,
        values: &mut [Value],
        base: gc::Mark,
    ) -> Result<()> {
        if !self.debug_state.operand_event(line) {
            return Ok(());
        }
        let start = self.stage_operands(target.as_deref_mut(), values, base);
        let result = self.expression_hook(line);
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, target, values);
        result
    }

    fn argument_call(expr: &Expr) -> bool {
        Self::may_call(expr, 4)
    }

    fn constructor_call(fields: &[(Option<Expr>, Expr)]) -> bool {
        Self::fields_call(fields, 4)
    }

    fn fields_call(fields: &[(Option<Expr>, Expr)], depth: u8) -> bool {
        fields.iter().any(|(key, value)| {
            key.as_ref().is_some_and(|k| Self::may_call(k, depth)) || Self::may_call(value, depth)
        })
    }

    // Bound repeated inspection of a deeply nested expression. Beyond
    // the lookahead we keep the prefix visible unconditionally.
    fn may_call(mut expr: &Expr, depth: u8) -> bool {
        while let Expr::Paren(inner) | Expr::Unary("not", inner) = expr {
            expr = inner;
        }
        let Some(next) = depth.checked_sub(1) else {
            return true;
        };
        match expr {
            Expr::Table(fields) => Self::fields_call(fields, next),
            Expr::Binary("and" | "or", a, b, _) => {
                Self::may_call(a, next) || Self::may_call(b, next)
            }
            // These operations can dispatch a metamethod even when
            // every operand is a simple local.
            Expr::Call(..)
            | Expr::Method(..)
            | Expr::Concat(..)
            | Expr::Unary(..)
            | Expr::Index(..)
            | Expr::Binary(..)
            | Expr::Chain(..) => true,
            _ => false,
        }
    }

    fn scalar_argument(
        &mut self,
        env: &Env,
        expr: &Expr,
        target: Option<&mut Value>,
        earlier: &mut [Value],
        base: gc::Mark,
    ) -> Result<Value> {
        if (target.is_some() || !earlier.is_empty()) && Self::argument_call(expr) {
            let values = self.nested_argument(env, expr, target, earlier, base)?;
            Ok(values.into_iter().next().unwrap_or(Value::Nil))
        } else {
            self.one(env, expr)
        }
    }

    fn argument_list(
        &mut self,
        env: &Env,
        exprs: &[Expr],
        receiver: Option<Value>,
        mut target: Option<&mut Value>,
        base: gc::Mark,
    ) -> Result<Values> {
        // Only calls and varargs expand. Other expressions can write a
        // single value into the argument list without a temporary Vec.
        let open = matches!(
            exprs.last(),
            Some(Expr::Call(..) | Expr::Method(..) | Expr::Vararg)
        );
        if let (true, None, [only]) = (open, &receiver, exprs) {
            if target.is_some() && !matches!(only, Expr::Vararg) {
                return self.nested_argument(env, only, target, &mut [], base);
            }
            return self.eval(env, only);
        }
        let mut out = Vec::with_capacity(exprs.len() + usize::from(receiver.is_some()));
        if let Some(value) = receiver {
            out.push(value);
        }
        if let Some((last, rest)) = exprs.split_last() {
            for expr in rest {
                let value =
                    self.scalar_argument(env, expr, target.as_deref_mut(), &mut out, base)?;
                out.push(value);
            }
            if open && !matches!(last, Expr::Vararg) {
                let values = self.nested_argument(env, last, target, &mut out, base)?;
                out.extend(values);
            } else if open {
                out.extend(self.eval(env, last)?);
            } else {
                let value = self.scalar_argument(env, last, target, &mut out, base)?;
                out.push(value);
            }
        }
        Ok(out)
    }"""
        constructor = """    fn constructor_fields(
        &mut self,
        env: &Env,
        fields: &[(Option<Expr>, Expr)],
        mut table: Value,
        base: gc::Mark,
        open: bool,
    ) -> Result<Value> {
        let depth = self.debug_state.stack.len();
        let earlier = self
            .debug_state
            .operands
            .iter()
            .filter(|(d, _)| *d == depth)
            .count();
        let live = env.bindings.len() + earlier;
        let batch = crate::compiler::constructor_batch(254usize.saturating_sub(live));
        let mut pending = Vec::new();
        let mut stored = 0usize;
        for (i, (field, expr)) in fields.iter().enumerate() {
            let last = i + 1 == fields.len();
            if let Some(k) = field {
                let key = if Self::argument_call(k) {
                    Operand::Saved(self.scalar_argument(
                        env,
                        k,
                        Some(&mut table),
                        &mut pending,
                        base,
                    )?)
                } else {
                    self.operand(env, k, false)?
                };
                let selected = k.fallthrough_operand();
                let key = match key {
                    Operand::Saved(value)
                        if selected.immediate_key().is_none()
                            && !matches!(selected, Expr::Bytes(s) if !env.save_field(true, s)) =>
                    {
                        pending.push(value);
                        None
                    }
                    other => Some(other),
                };
                let value =
                    self.scalar_argument(env, expr, Some(&mut table), &mut pending, base)?;
                let index = match key {
                    Some(key) => key.read(self, env),
                    None => pending.pop().ok_or("missing constructor key")?,
                };
                let index = Key::writable(index).map_err(|err| self.context(err.into(), env, k))?;
                self.checked_set(table_id(table.clone())?, index, value)?;
            } else if last && open {
                let values = if matches!(expr, Expr::Vararg) {
                    self.eval(env, expr)?
                } else {
                    self.nested_argument(env, expr, Some(&mut table), &mut pending, base)?
                };
                pending.extend(values);
            } else {
                let value =
                    self.scalar_argument(env, expr, Some(&mut table), &mut pending, base)?;
                pending.push(value);
            }
            if !pending.is_empty() && (last || pending.len() == batch) {
                let id = table_id(table.clone())?;
                self.reserve_list(id, stored + pending.len())?;
                for value in pending.drain(..) {
                    stored += 1;
                    self.checked_set(id, Key::Int(stored as i64), value)?;
                }
                self.roots.restore(base);
                self.roots.value(&table);
            }
        }
        Ok(table)
    }"""
        indexed_operand = """            Expr::Index(base, key) => {
                let mark = self.roots.mark();
                let mut table = self.operand(env, base, true)?;
                let k = match &mut table {
                    Operand::Saved(value) => {
                        self.scalar_argument(env, key, Some(value), &mut [], mark)?
                    }
                    _ => self.one(env, key)?,
                };
                let receiver = table.read(self, env);
                let operation = self
                    .lookup_op(receiver.clone(), k)
                    .map_err(|err| self.context(err, env, base))?;
                if let meta::Operation::Call(_, args, _) = &operation {
                    let upfield = matches!(base.as_ref(), Expr::Var(n) if env.locals.contains_key(n.as_str()))
                        && matches!(key.fallthrough_operand(), Expr::Bytes(s) if !env.save_field(true, s));
                    let saved = (!upfield && Self::source_temporary(env, base)).then_some(receiver);
                    let local = matches!(key.fallthrough_operand(), Expr::Var(n)
                        if env.locals.get(n).is_some_and(|cell| !env.captured_slot(n, cell)));
                    let index = (!local).then(|| at(args, 1));
                    let (first, last) = Self::field_prefix(env, expr, saved, index);
                    let mut slots: Values = first.into_iter().chain(last).collect();
                    self.source_metamethod(env, "index", operation, &mut slots, mark)?
                } else {
                    operation.finish(self)?
                }
            }"""
        source_dispatch = """    fn source_temporary(env: &Env, expr: &Expr) -> bool {
        match expr.fallthrough_operand() {
            Expr::Var(name) => env
                .locals
                .get(name)
                .is_none_or(|cell| env.captured_slot(name, cell)),
            expr => !expr.deferred_key(),
        }
    }

    // The callback arguments are copies. Its caller can still edit
    // an enclosing call's prefix or an earlier concatenation operand.
    #[cold]
    fn source_metamethod(
        &mut self,
        env: &Env,
        op: &str,
        operation: meta::Operation,
        slots: &mut [Value],
        mark: gc::Mark,
    ) -> Result<Value> {
        if let Some(frame) = self.debug_state.locals.last_mut() {
            frame.source(env);
        }
        let start = self.stage_operands(None, slots, mark);
        let result = self.finish_binary(op, operation);
        if result.is_err() {
            self.capture_operands();
        }
        self.restore_operands(start, None, slots);
        result
    }

    fn eval_scalar(&mut self, env: &Env, expr: &Expr) -> Result<Value> {
        let v = match expr {
            Expr::Nil => Value::Nil,
            Expr::Bool(x) => Value::Bool(*x),
            Expr::Int(x) => Value::Int(*x),
            Expr::Float(x) => Value::Float(*x),
            Expr::Bytes(s) => Value::Bytes(s.clone()),
            Expr::Var(name) => match env.locals.get(name.as_str()) {
                Some(cell) => env.resolve(self, name, cell).borrow().clone(),
                None => {
                    let globals = env.globals(self);
                    self.lookup_identifier(globals, name)?.finish(self)?
                }
            },
            Expr::Vararg | Expr::Call(..) | Expr::Method(..) => unreachable!("open result"),
            Expr::Paren(e) => self.one(env, e)?,
            Expr::Unary(op, e) => {
                let mark = self.roots.mark();
                let value = self.one(env, e)?;
                let operation = self
                    .prepare_unary(op, value)
                    .map_err(|err| self.context(err, env, e))?;
                if let meta::Operation::Call(_, args, _) = &operation {
                    let mut slots = Self::source_temporary(env, e).then(|| at(args, 0));
                    self.source_metamethod(env, op, operation, slots.as_mut_slice(), mark)?
                } else {
                    operation.finish(self)?
                }
            }"""
        if vm.count(source_dispatch) != 1:
            raise ValueError("review source dispatch operand staging and restoration")
        if vm.count(indexed_operand) != 1:
            raise ValueError("review saved operand across computed table key")
        if (vm.count(constructor) != 1
                or vm.count("if (hash != 0 && (array != 0 || open)) || Self::constructor_call(fields) {") != 1
                or vm.count("return self.constructor_fields(env, fields, Value::Table(id), base, open);") != 1):
            raise ValueError("review constructor staging, records and SETLIST publication")
        debug = (ROOT / "src/debug.rs").read_text(encoding="utf8")
        pending_line = """    pub(super) fn operand_event(&self, line: u32) -> bool {
        self.hook_enabled
            && !self.busy
            && self.mask.contains(&b'l')
            && self.sites.last().map_or(-1, CallSite::line) != i64::from(line)
    }"""
        prepare = """    fn prepare_call(&mut self, env: &Env, expr: &Expr) -> Result<(Value, Values)> {
        match expr {
            Expr::Call(f, args, line) => {
                let mark = self.roots.mark();
                let mut target = self.one(env, f)?;
                let mut argv = self.argument_list(env, args, None, Some(&mut target), mark)?;
                if self.debug_state.hook_enabled {
                    self.operand_line(*line, Some(&mut target), &mut argv, mark)?;
                }
                let call = (target, argv);
                if let Some(l) = self.debug_state.locals.last_mut() {
                    l.source(env);
                }
                self.debug_state.source_line(*line);
                self.check_callable(&call.0)
                    .map_err(|err| self.context_at(err, env, f, Some(*line)))?;
                Ok(call)
            }
            Expr::Method(base, name, args, line) => {
                let mark = self.roots.mark();
                let recv = self.one(env, base)?;
                let mut f = self
                    .lookup_identifier(recv.clone(), name)
                    .map_err(|err| self.context(err, env, base))?
                    .finish(self)?;
                self.roots.value(&f);
                let mut argv = self.argument_list(env, args, Some(recv), Some(&mut f), mark)?;
                if self.debug_state.hook_enabled {
                    self.operand_line(*line, Some(&mut f), &mut argv, mark)?;
                }
                if let Some(l) = self.debug_state.locals.last_mut() {
                    l.source(env);
                }
                self.debug_state.source_line(*line);
                self.check_callable(&f)
                    .map_err(|err| self.context_at(err, env, expr, Some(*line)))?;
                Ok((f, argv))
            }
            _ => Err("call expression expected".into()),
        }
    }"""
        if debug.count(pending_line) != 1 or vm.count(prepare) != 1:
            raise ValueError("review source line event and editable call positions")
        preserve = """    pub(super) fn preserve_operands(&mut self, slots: &[(usize, Value)], depth: usize) {
        if self.failed_operands {
            return;
        }
        self.failed_operands = true;
        let label: Rc<str> = Rc::from("(temporary)");
        let bindings = Rc::make_mut(&mut self.bindings);
        for (owner, value) in slots {
            if *owner == depth {
                bindings.push((label.clone(), Rc::new(RefCell::new(value.clone()))));
            }
        }
    }

    pub(super) fn source(&mut self, env: &Env) {
        if self.failed_operands {
            return;
        }
        self.view = None;
        self.bindings = env.bindings.clone();"""
        bindings = (ROOT / "src/locals.rs").read_text(encoding="utf8")
        if bindings.count(preserve) != 1 or bindings.count("failed_operands: false,") != 1:
            raise ValueError("review protected source frame operand snapshot")
        if (vm.count(staged) != 1
                or vm.count("self.argument_list(env, exprs, None, None, self.roots.mark())") != 1
                or vm.count("&& !Self::argument_call(index)") != 1
                or debug.count("for (_, value) in &self.operands {\n            visit(value);\n        }") != 1):
            raise ValueError("review nested call prefix visibility and root replacement")
        entry = vm[vm.index("    fn eval_call("):vm.index("    fn call(")]
        one = vm[vm.index("    fn one("):vm.index("    fn eval(")]
        evaluation = vm[vm.index("    fn eval("):vm.index("    fn eval_scoped")]
        selected = """            let value = match &env.varargs {
                Varargs::None => return Err("unexpected '...'".into()),
                Varargs::Hidden(v) => locals::with_extra(v.as_ref(), |args| at(args, 0)),
                Varargs::Named(slot) => at(
                    &self
                        .expand_varargs(slot.borrow().clone(), Some(1), env.bindings.len())
                        .map_err(|err| self.context(err, env, expr))?,
                    0,
                ),
            };
            self.roots.value(&value);
            return Ok(value);"""
        if (vm.count(".invoke_evaluated(") != 2 or vm.count(".eval_call(") != 2
                or selected not in one or "self.roots.restore(" in entry
                or vm.count("vm.eval_call(env, expr, caller)") != 2
                or vm.count("let limit = self.eval_dispatch_limit(&mark);\n"
                            "        let result = self.guarded_to(limit, |vm| evaluate(vm, mark));") != 1
                or vm.count("mark = caller;") != 2
                or vm.count("self.roots.restore(mark);\n            match self.block_from(&mut env, &closure.body, 0)?") != 1
                or vm.count("self.roots.restore(mark);\n                let stripped") != 1
                or "self.roots.values(&values);\n        Ok(values)" not in evaluation
                or any(fragment not in entry for fragment in (
                    "let f = self.one(env, target)?;",
                    "let index = self.one(env, index)?;",
                    "argv.extend(self.eval(env, &Expr::Vararg)?);",
                    "self.invoke_evaluated(f, argv, call_symbol(env, expr), caller)",
                    "self.invoke_evaluated(f, args, call_symbol(env, expr), caller)",
                    "let limit = self.dispatch_limit(&f, &caller);",
                    "self.guarded_to(limit, |vm| vm.debug_call(f, args, name, false, caller))",
                ))):
            raise ValueError("review source call operand root coverage")
        rust = rust.replace("fn value(&mut self, value: &Value) {",
                            "fn value(&mut self, value: &Value) -> () {")
    if name in ("partition", "sort_range"):
        # Keep the loops and all executable statements. Only proof
        # annotations and the source of the fresh pivot seed differ.
        verus, loops = re.subn(
            r"(?m)(loop|while lo < hi)\n +invariant [^\n]+\n +decreases [^\n]+\n +\{",
            r"\1 {", verus)
        if loops != 4:
            raise ValueError("review table.sort loop invariants")
        verus = verus.replace("            let ghost previous = i;\n", "")
        if name == "sort_range":
            rust = rust.replace("        use std::hash::{BuildHasher, RandomState};\n", "")
            rust = rust.replace("seed = RandomState::new().hash_one(0_u64) as u32;",
                                "seed = self.next_seed();")
    if name == "sequence_write":
        host = """        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if self.peer.is_some() {
            // lua_seti keeps the source slot live. A slow table insertion
            // also anchors the final destination, after any redirects.
            // Separate dispatch so a throwing __newindex callback keeps
            // its own frame instead of acquiring these temporary slots.
            let operation = self.assign_op(dst.clone(), Value::Int(to), value.clone());
            if operation.is_err()
                && let Some(anchor) = self.slow_set_anchor(dst)
            {
                self.host_error_frame(|| {
                    let mut slots = _args.to_vec();
                    if _copied {
                        slots.push(value);
                    }
                    slots.push(anchor);
                    slots
                })?;
            }
            return operation?.finish(self).map(drop);
        }
"""
        anchor = """    pub(super) fn slow_set_anchor(&self, dst: &Value) -> Option<Value> {
        let mut target = dst.clone();
        for _ in 0..2000 {
            match self.metamethod(&target, "__newindex") {
                Some(Value::Native(_) | Value::Function(_)) => return None,
                Some(next) => target = next,
                None => return matches!(target, Value::Table(_)).then_some(target),
            }
        }
        None
    }"""
        direct = """                        let operation = self.assign_op(table.clone(), key, value);
                        if operation.is_err()
                            && let Some(anchor) = self.slow_set_anchor(&table)
                        {
                            s.values.push(anchor);
                        }
                        self.host_finish_operator(s, operation?)?;
                    }"""
        api = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
        if rust.count(host) != 1 or rust.count(anchor) != 1 or api.count(direct) != 1:
            raise ValueError("review failed sequence write anchors and retained operands")
        rust = rust.replace(host, "")
    if name in ("sort_get", "sort_swap", "partition", "sort_range", "identity",
                "host_lua_status", "test_count", "has_thread", "resumed_prefix", "is_yieldable", "enter", "leave", "switch",
                "value", "sequence_read", "sequence_write", "copy_index",
                "close_metamethod", "protected_error", "set_host_hook", "frame", "mark", "restore", "finish_mark", "batch", "pop_from", "pause_hook", "take_destination",
                "threshold", "due", "register_overflow", "charges_until_due", "forget_wrapper", "truncate", "accept", "complete", "evaluate"):
        methods = re.findall(rf"^    (?:pub\(super\) )?fn {name}\(.*?^    \}}$", rust, re.M | re.S)
        if len(methods) != 1:
            raise ValueError(f"expected exactly one {name} method")
        rust = dedent(methods[0])
    # The last return arrow on the signature line belongs to the kernel.
    # A callback parameter such as FnOnce(Object) -> bool also has one.
    signature_name = re.escape(name + ("<K: Copy + Ord>" if name in ("pop_mark", "defer_value") else ""))
    if name == "leave_library_heap":
        signature_name += "<T>"
    if name == "live_upvalues":
        signature_name += "<'a>"
    signatures = re.findall(rf"^((?:pub\((?:super|crate)\) )?fn {signature_name}\(.*?\) -> )((?:(?!\) -> )[^\n])+?) \{{\n(.*?)^\}}$", rust, re.M | re.S)
    if len(signatures) != 1:
        raise ValueError(f"{name} expected exactly one Rust function")
    head, ty, body = signatures[0]
    if model == "fragments/metamethod_site":
        head = "pub(crate) " + head
    head = indent(head, "    ")
    pattern = (
        rf"^{re.escape(head)}\(\w+: {re.escape(ty)}\)\n"
        r"(?:(?!^    \}).)*?^        // START RUST\n"
        r"(.*?)^        // END RUST\n    \}$"
    )
    matches = re.findall(pattern, verus, re.S | re.M)
    if len(matches) != 1 or dedent(matches[0]) != dedent(body):
        raise ValueError(f"{name} mismatch between src/{module}.rs and verification/{model}.rs")
    print(f"{name} matches")


def check_calendar():
    rust = (ROOT / "src/os.rs").read_text(encoding="utf8")
    model = (ROOT / "verification/calendar.smt2").read_text(encoding="utf8")
    for name in ("DAY", "january", "month_lengths", "display_year", "from_time",
                 "week", "field_limits", "checked_field", "constructor",
                 "week_fields", "century"):
        quoted = re.findall(rf"^; BEGIN {name}\n(.*?)^; END {name}$", model, re.M | re.S)
        if len(quoted) != 1 or not quoted[0].strip():
            raise ValueError(f"expected one calendar arithmetic excerpt for {name}")
        lines = quoted[0].splitlines()
        if any(line != ";" and not line.startswith("; ") for line in lines):
            raise ValueError(f"unexpected SMT command in calendar excerpt for {name}")
        excerpt = "\n".join(line[2:] for line in lines)
        if rust.count(f"\n{excerpt}\n") != 1:
            raise ValueError(f"review the calendar arithmetic projection for {name}")
    print("Gregorian and ISO week arithmetic excerpts match")


def check_decimal_roundtrip():
    # These are the calls at which the numerical contract assumes a
    # nearest decimal result and a nearest binary64 parser, respectively.
    source = (ROOT / "src/format.rs").read_text(encoding="utf8")
    stdlib = (ROOT / "src/stdlib.rs").read_text(encoding="utf8")
    for text, snippet in (
        (source, """    let general = matches!(kind, b'g' | b'G');
    let places = if general {
        precision.saturating_sub(1)
    } else {
        precision
    };"""),
        (source, 'let exp = format!("{n:.places$e}");'),
        (source, """        if general && (-4..=places as i32).contains(&power) {
            let count = (places as i32 - power) as usize;
            format!("{n:.count$}")"""),
        (source, 'for form in [b"%.16e".as_slice(), b"%#.17g"]'),
        (source, 'for form in [b"%.15e".as_slice(), b"%#.16g"]'),
        (stdlib, 'Token::Float(unsigned.parse().ok()?)'),
    ):
        if text.count(snippet) != 1:
            raise ValueError("review decimal round-trip assumptions")


def check_hex_format():
    source = (ROOT / "src/format.rs").read_text(encoding="utf8")
    model = (ROOT / "verification/hex_format.smt2").read_text(encoding="utf8")
    for name, pad in (("float", "    "), ("hex_float", "")):
        code = re.findall(rf"^{pad}fn {name}\(.*?^{pad}\}}$", source, re.M | re.S)
        block = re.findall(rf"^; BEGIN {name}\n(.*?)^; END {name}$", model, re.M | re.S)
        if len(code) != 1 or block != [indent(code[0], "; ") + "\n"]:
            raise ValueError(f"review hexadecimal formatting correspondence for {name}")
    quoted = """        Value::Float(f) => {
            let sign = if f.is_sign_negative() { "-" } else { "" };
            let s = if f.is_nan() {
                "(0/0)".to_owned()
            } else if f.is_infinite() {
                format!("{sign}1e9999")
            } else {
                format!("{sign}0x{}", hex_float(f.abs(), None, false))
            };
            Ok(s.into_bytes())
        }"""
    if source.count(quoted) != 1:
        raise ValueError("review quoted numeric literals and hexadecimal formatting")
    lexer = (ROOT / "src/lexer.rs").read_text(encoding="utf8")
    for name in ("hex_float", "hex_mantissa_step"):
        code = re.findall(rf"^fn {name}\(.*?^\}}$", lexer, re.M | re.S)
        block = re.findall(rf"^; BEGIN lexer::{name}\n(.*?)^; END lexer::{name}$", model, re.M | re.S)
        if len(code) != 1 or block != [indent(code[0], "; ") + "\n"]:
            raise ValueError(f"review canonical hexadecimal parser correspondence for {name}")
    if (model.count("(check-sat)") != 16
            or model.count("(assert (canonical sig e))") != 1
            or model.count("(assert (not (and scan-prefix zero-step)))") != 1):
        raise ValueError("review canonical hexadecimal parser coverage")
    queries = re.findall(r"^\(push\).*", model, re.M)
    if queries != [
        f"(push) (assert (not (agrees (_ bv{p} 64)))) (check-sat) (pop)"
        for p in range(14)
    ] + ["(push)", "(push)"]:
        raise ValueError("review precision coverage for hexadecimal formatting")


def check_mixed_order(sources, model):
    """Bind the integer model to reviewed comparison paths and Kani partitions."""
    for module, name in (
        ("meta", "numeric_primitive"),
        ("ops", "equal"),
        ("stdlib", "less"),
        ("stdlib", "exact_int"),
        ("stdlib", "integer_float_order"),
        ("stdlib", "binary64_rank"),
    ):
        key = f"{module}::{name}"
        code = re.findall(
            rf"^(?:pub\(\w+\) )?fn {name}\(.*?^\}}$", sources[module], re.M | re.S
        )
        block = re.findall(rf"^; BEGIN {key}\n(.*?)^; END {key}$", model, re.M | re.S)
        if len(code) != 1 or block != [indent(code[0], "; ") + "\n"]:
            raise ValueError(f"review mixed ordering correspondence for {key}")

    for module, route in (
        ("vm", '"math.min" | "math.max" => self.math_extreme(name, args, caller.copied()),'),
        ("meta", """        if numeric_primitive(op, &a, &b)
            || (matches!(op, "<" | "<=" | ">" | ">=")
                && matches!((&a, &b), (Value::Bytes(_), Value::Bytes(_))))
            || (!matches!((&a, &b), (Value::Bytes(_), _) | (_, Value::Bytes(_)))
                && self.raw_metatable(&a).is_none()
                && self.raw_metatable(&b).is_none())
        {
            return binary(op, a, b).map(Operation::Ready);
        }"""),
        ("ops", '"==" => return Ok(Bool(equal(&a, &b))),'),
        ("ops", '"~=" => return Ok(Bool(!equal(&a, &b))),'),
        ("ops", '"<" | "<=" => return Ok(Bool(less(&a, &b)? || (op == "<=" && equal(&a, &b)))),'),
        ("ops", '">" | ">=" => return Ok(Bool(less(&b, &a)? || (op == ">=" && equal(&a, &b)))),'),
    ):
        if sources[module].count(route) != 1:
            raise ValueError(f"review comparison dispatch in {module}")

    fraction_bits = 52
    cutoff = 1023 + fraction_bits
    overflow = 1023 + 64
    for name, op in (("small", "<"), ("large", ">=")):
        expected = f"""#[cfg(kani)]
#[kani::proof]
fn mixed_{name}_binary64() {{
    let raw = kani::any::<u64>();
    let i = kani::any::<i64>();
    kani::assume(((raw >> {fraction_bits}) & 0x7ff) {op} {cutoff});
    assert!(integer_float_order(i, f64::from_bits(raw)) == binary64_rank(i, raw));
}}"""
        if sources["stdlib"].count(expected) != 1:
            raise ValueError(f"review {name} binary64 exponent partition")

    smt = re.sub(r";[^\n]*", "", model)
    units = [str(1 << power) for power in range(63 - fraction_bits)]
    if (re.findall(r"\(= u (\d+)\)", smt) != units
            or re.findall(r"\(valid a (\d+)\)", smt) != units):
        raise ValueError("review signed integer rounding interval coverage")
    for term in (
        f"(define-fun m () Int {1 << fraction_bits})",
        "(define-fun h () Int (* 2 m))",
        f"(define-fun limit () Int (* {units[-1]} h))",
        f"(< exponent {cutoff})",
        f"(ite (= exponent 0) {cutoff - 1} (- {cutoff} exponent))",
        "(ite (= exponent 0) 0 m)",
        "(= (mod q 2) 1)",
        f"(< exponent {overflow})",
        f"(<= {overflow} exponent)",
        "(<= 1 s 2048)",
        "(>= s 4096)",
        "(< exponent 2047)",
    ):
        if smt.count(term) != 1:
            raise ValueError(f"review binary64 arithmetic model for {term}")
    for term in (
        "(ite (>= z (* limit s)) (- 1)",
        "(and (<= (- (* limit s)) z) (< z (* limit s)) (= r 0))",
        "(or (= r 0) (< x h))",
        "(distinct runtime oracle)",
        "(distinct runtime (cmp (* a s) z))",
        "(distinct (- runtime) (cmp z (* a s)))",
        "(distinct equal (= runtime 0))",
        "(distinct (not equal) (distinct runtime 0))",
        "(distinct (or (= runtime (- 1)) equal) (<= runtime 0))",
        "(distinct (or (= runtime 1) equal) (>= runtime 0))",
    ):
        if smt.count(term) != 1:
            raise ValueError(f"review finite comparison composition for {term}")
    if smt.count("(check-sat)") != 17:
        raise ValueError("review mixed ordering proof obligations")

    bits = (ROOT / "verification/mixed_bits.smt2").read_text(encoding="utf8")
    bits = re.sub(r";[^\n]*", "", bits)
    for term in (
        f"(bvlshr raw (_ bv{fraction_bits} 64))",
        f"(bvsub (_ bv{cutoff} 64) exp)",
        f"(bvsub exp (_ bv{cutoff} 64))",
        f"(bvult exp (_ bv{overflow} 64))",
        f"(bvugt k (_ bv{fraction_bits} 64))",
        f"(bvugt j (_ bv{overflow - cutoff - 1} 64))",
        f"((_ zero_extend {fraction_bits}) x)",
    ):
        if bits.count(term) != 1:
            raise ValueError(f"review binary64 bit model for {term}")
    if bits.count("(check-sat)") != 5:
        raise ValueError("review mixed ordering bit obligations")

    ieee = (ROOT / "verification/mixed_float.smt2").read_text(encoding="utf8")
    ieee = re.sub(r";[^\n]*", "", ieee)
    for term in (
        f"(define-sort F () (_ FloatingPoint 11 {fraction_bits + 1}))",
        f"(bvsub (_ bv{cutoff} 64) e)",
        f"(bvuge e (_ bv{overflow - 1} 64))",
        "(and (fp.geq x lower) (fp.lt x upper))",
        "(fp.isZero (fp.sub RNE x (fp.roundToIntegral RTZ x)))",
        "((_ fp.to_sbv 64) RTZ x)",
        "inside\n            (fp.eq y x)",
    ):
        if ieee.count(term) != 1:
            raise ValueError(f"review IEEE conversion model for {term}")
    if ieee.count("(check-sat-using ") != 6:
        raise ValueError("review mixed IEEE conversion obligations")

    cast = (ROOT / "verification/mixed_cast.smt2").read_text(encoding="utf8")
    cast = re.sub(r";[^\n]*", "", cast)
    last = 63 - (fraction_bits + 1)
    if re.findall(r"\(bin \(_ bv(\d+) 64\)\)", cast) != [str(n) for n in range(1, last + 1)]:
        raise ValueError("review integer cast binade coverage")
    for term in (
        f"((_ to_fp 11 {fraction_bits + 1}) RNE i)",
        f"(bvshl (bvadd (_ bv{cutoff} 64) k) (_ bv{fraction_bits} 64))",
        f"(and (bvuge k (_ bv1 64)) (bvule k (_ bv{last} 64)))",
        "(assert (failure k))",
        "(assert (bvule mag h))",
        "(distinct i ((_ fp.to_sbv 64) RTZ y))",
    ):
        if cast.count(term) != 1:
            raise ValueError(f"review signed integer cast model for {term}")
    if cast.count("(check-sat-using ") != 3:
        raise ValueError("review mixed cast obligations")

    for path, expressions in (
        ("src/host_api.rs", (
            "as_float(&x).map(super::host_number::encode)",
            "5 => Float(super::host_number::decode(b)),",
        )),
        ("c-host/client.c", (
            'int64_t bits=R("tonum",i,0);',
            "double n; restore_number(&n,bits); return n;",
            'R("push",5,number_bits(&n));',
        )),
    ):
        code = (ROOT / path).read_text(encoding="utf8")
        if any(code.count(expr) != 1 for expr in expressions):
            raise ValueError(f"review C number representation route in {path}")


def check_math_order():
    rust = (ROOT / "src/vm.rs").read_text(encoding="utf8")
    model = (ROOT / "verification/math_order.rs").read_text(encoding="utf8")
    code = re.findall(r"^    fn math_extreme\(.*?^    \}$", rust, re.M | re.S)
    block = re.findall(r"^// BEGIN math_extreme\n(.*?)^// END math_extreme$", model, re.M | re.S)
    if len(code) != 1 or len(block) != 1:
        raise ValueError("expected one ordering primitive and one reviewed excerpt")
    excerpt = "\n".join(line.removeprefix("// ") for line in block[0].splitlines())
    if dedent(code[0]) != excerpt:
        raise ValueError("review operand order, slot lifetime and winner selection")
    sources = {
        module: (ROOT / f"src/{module}.rs").read_text(encoding="utf8")
        for module in ("ops", "meta", "stdlib")
    }
    sources["vm"] = rust
    check_mixed_order(sources, (ROOT / "verification/mixed_order.smt2").read_text(encoding="utf8"))
    print("ordering primitive matches")


def check_load_reader_boundary():
    source = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
    dispatcher = re.findall(r"^    fn run_stack\(.*?^    \}$", source, re.M | re.S)
    # Keep the entire interval through restoration so an early result
    # propagation or a conditional restore also invalidates the check.
    boundary = """// A reader catches errors locally. Synchronous library
// callbacks must also expose edited native slots to
// the nearest handler before the callback unwinds.
let reader = matches!(target, Value::Native("load"))
    && matches!(args.first(), Some(Value::Function(_) | Value::Native(_)));
let library = matches!(
    target,
    Value::Native(
        "ipairsaux"
            | "math.min"
            | "math.max"
            | "tostring"
            | "table.concat"
            | "table.insert"
            | "table.move"
            | "table.remove"
            | "table.sort"
            | "table.unpack"
            | "string.gsub"
    )
);
let saved = if reader || library {
    stack.iter().rev().find_map(|activation| {
        let Activation::Protected(handler, base) = activation else {
            return None;
        };
        let lua = base.is_none()
            && (synchronous_library
                || self.threads.yield_depth == Some(self.depth + 1));
        let active = handler.as_ref().map(|handler| {
            let (value, slot) = handler.resolve();
            let mut active = self.active_handler(value, lua);
            if slot.is_some() {
                active.slot = slot;
            }
            active
        });
        Some(std::mem::replace(&mut self.close_handler, active))
    })
} else {
    None
};
let trace_library = library
    && saved.is_some()
    && self.close_handler.is_some()
    && self.debug_state.failed.is_none();
if trace_library {
    self.debug_state.failed = Some(Vec::new());
}
// Coroutine frames already have debug slots. The first
// non-yieldable activation also occupies a caller slot.
let previous_usage = if let Some(memory) = &mut self.test_heap
    && self.threads.yield_depth != Some(self.depth + 1)
{
    let (depth, capacity) = memory.frames.active;
    memory.frames.active = (
        depth + stack.len().saturating_sub(1),
        capacity + stack.capacity(),
    );
    Some((depth, capacity))
} else {
    None
};
#[cfg(feature = "c-host")]
let original = if self.peer.is_some() {
    base_error_prefix(&target, &args)
} else {
    None
};
#[cfg(feature = "c-host")]
// API-style native errors may leave a partial stack.
// Only the unprotected activation publishes it.
let capture = matches!(target, Value::Native(_) | Value::Function(_))
    && self.threads.peer_failure.is_some()
    && self.debug_state.require_base.is_none()
    && protected_boundary(stack).is_none();
#[cfg(feature = "c-host")]
if capture {
    self.threads.peer_failure.as_mut().unwrap().base_error_depth =
        Some(self.depth + 1);
}
#[cfg(feature = "c-host")]
let trace_nested = capture
    && self.threads.yield_depth == Some(self.depth + 1)
    && self.debug_state.failed.is_none()
    && self.debug_state.retry_depth.is_none()
    && (self.host_require_target(&target)
        || matches!(target, Value::Native("math.min" | "math.max")));
#[cfg(feature = "c-host")]
if trace_nested {
    // A loader or an ordering metamethod can throw from
    // a nested Lua activation. Retain the innermost error
    // or assert frame, respecting inner protected calls.
    self.debug_state.require_base = Some(self.debug_state.stack.len());
    self.debug_state.failed = Some(Vec::new());
    self.debug_state.retry_depth = Some(self.native_depth);
}
// Named Lua calls on the heap charge native depth even
// though they introduce no protection boundary. Keep
// the base throw inspectable across just those calls.
#[cfg(all(feature = "c-host", target_os = "linux"))]
let bridge_depth = if matches!(target, Value::Native("error" | "assert"))
    && self.debug_state.bridge_entry.is_some()
    && let Some(depth) = self.debug_state.retry_depth
    && depth < self.native_depth
    && stack.iter().all(|entry| matches!(entry, Activation::Lua(_)))
    && stack.iter().filter(|entry| {
        matches!(entry, Activation::Lua(f) if f.native_dispatch)
    }).count() == self.native_depth - depth
{
    self.debug_state.retry_depth.replace(self.native_depth)
} else {
    None
};
// An unprotected native entry has not pushed its
// own function yet. A continuation below already has.
#[cfg(feature = "c-host")]
let saved_prefix = if capture
    && let Value::Function(id) = &target
    && matches!(self.callbacks.get(id), Some(super::Callback::Peer(h)) if *h > 0)
    && let Some(failure) = &mut self.threads.peer_failure
{
    let prefix = self.debug_state.stack.len();
    Some(failure.replace_prefix((prefix, prefix)))
} else {
    None
};
let result = if !tail
    && redirects == 0
    && name.is_none()
    && matches!(
        target,
        Value::Native(
            "coroutine.resume"
                | "string.gsub"
                | "string.format"
                | "print"
                | "tostring"
                | "ipairsaux"
        ) | Value::Function(_)
    )
    && let Some(Activation::Lua(caller)) = stack.last()
    && caller.release_arguments(self, &target, &args)
{
    let outcome = self.invoke_transferred(target.clone(), args);
    if let Ok(values) = &outcome {
        self.roots.values(values);
    }
    outcome
} else {
    let label = name
        .take()
        .map(|(n, k): (&str, &'static str)| (n.as_bytes(), k));
    let outcome = self.invoke_scoped(target.clone(), args, label, false);
    if let Ok(values) = &outcome {
        self.roots.values(values);
    }
    outcome
};
#[cfg(feature = "c-host")]
if let Some(saved) = saved_prefix
    && let Some(failure) = &mut self.threads.peer_failure
{
    failure.replace_prefix(saved);
}
#[cfg(all(feature = "c-host", target_os = "linux"))]
if let Some(depth) = bridge_depth {
    self.debug_state.retry_depth = Some(depth);
}
#[cfg(feature = "c-host")]
let restored =
    trace_nested && self.finish_require_trace(result.is_err(), stack);
#[cfg(not(feature = "c-host"))]
let restored = false;
#[cfg(feature = "c-host")]
if capture {
    self.threads.peer_failure.as_mut().unwrap().base_error_depth = None;
}
if let Some(usage) = previous_usage {
    self.test_heap_mut().frames.active = usage;
}
if trace_library {
    self.debug_state.failed = None;
}
if let Some(previous) = saved {
    if library && result.is_err() {
        *resumed_error =
            self.close_handler.as_ref().is_some_and(|h| h.transformed);
    }
    self.close_handler = previous;
}
if std::mem::take(&mut self.debug_state.native_yield) {"""
    if len(dispatcher) != 1 or dispatcher[0].count(indent(boundary, " " * 24)) != 1:
        raise ValueError("review nearest protected handler selection and restoration for load(reader)")
    print("load(reader) protected handler selection and restoration match")


def check_handler_frames():
    model = (ROOT / "verification/handler_frames.rs").read_text(encoding="utf8")
    for module, signature in (
        ("traceback", "pub(in crate::vm) fn restore_handler_frames"),
        ("coroutine", "fn finish_require_trace"),
        ("coroutine", "pub(super) fn bridge_entry"),
        ("bytevm", "pub(super) fn bridge_error_slots"),
        ("bytevm", "fn operand_label"),
        ("host_api", "pub(super) fn host_callback"),
        ("debug", "pub(super) fn nested_base_throw"),
        ("debug", "pub(super) fn sole_base_throw"),
        ("vm", "fn retain_loader_closers"),
        ("vm", "fn native_subcall_transfer"),
    ):
        rust = (ROOT / f"src/{module}.rs").read_text(encoding="utf8")
        name = signature.split()[-1]
        pattern = rf"^    {re.escape(signature)}\(.*?^    \}}$"
        code = re.findall(pattern, rust, re.M | re.S)
        if name == "native_subcall_transfer":
            host = '    #[cfg(feature = "c-host")]\n'
            code = [body for body in code if host + body in rust]
        block = rf"^// BEGIN {name}\n(.*?)^// END {name}$"
        projection = re.findall(block, model, re.M | re.S)
        if len(code) != 1 or len(projection) != 1:
            raise ValueError(f"expected one handler frame restoration excerpt for {name}")
        excerpt = "\n".join(line.removeprefix("// ") for line in projection[0].splitlines())
        if dedent(code[0]) != excerpt:
            raise ValueError(f"review handler frame ordering, slot roots and cleanup in {name}")
    for module, name in (
        ("host_api", "host_finish_failure"),
        ("host_api", "host_protection_step"),
        ("coroutine", "protected_loader_capture"),
        ("host_api", "require_bridge_dispatch"),
        ("vm", "require_bridge_capture"),
        ("vm", "require_bridge_entry"),
        ("bytevm", "require_bridge_park"),
        ("coroutine", "require_bridge_heap_guard"),
        ("coroutine", "require_bridge_heap_save"),
        ("coroutine", "require_bridge_retry_scope"),
        ("coroutine", "heap_marker_fresh_spare"),
        ("coroutine", "heap_marker_accept"),
        ("coroutine", "heap_marker_named_step"),
        ("coroutine", "heap_marker_repay_recovery"),
        ("coroutine", "heap_marker_sync_floor"),
        ("traceback", "require_bridge_retry_capture"),
        ("vm", "require_bridge_retry_error_prefix"),
        ("coroutine", "heap_hook_entry_guard"),
        ("coroutine", "heap_hook_dofile_entry"),
        ("coroutine", "heap_hook_pairs_entry"),
        ("coroutine", "heap_hook_protected_entry"),
        ("coroutine", "heap_hook_protected_immediate"),
        ("coroutine", "heap_hook_lua_entry"),
        ("coroutine", "heap_hook_native_return"),
        ("coroutine", "heap_hook_lua_return"),
        ("coroutine", "heap_hook_fallback_return"),
        ("coroutine", "heap_hook_finish"),
        ("coroutine", "heap_hook_protected_recovery"),
        ("debug", "heap_hook_row_push"),
        ("debug", "heap_hook_row_pop"),
        ("coroutine", "heap_boundary_fresh_stack"),
        ("coroutine", "heap_boundary_push_lua"),
        ("coroutine", "heap_boundary_step_lua"),
        ("bytevm", "heap_boundary_fresh_mark"),
        ("bytevm", "heap_boundary_step_refresh"),
        ("bytevm", "heap_boundary_refresh_trace"),
        ("bytevm", "heap_boundary_close_restore"),
        ("coroutine", "heap_boundary_thread_seed"),
        ("coroutine", "resume_transfer_root"),
        ("coroutine", "resume_active_peer_failure"),
        ("coroutine", "resume_state_publication"),
        ("gc", "thread_object_from_value"),
        ("gc", "thread_object_registrar"),
        ("coroutine", "thread_wrapper_lookup"),
        ("gc", "heap_boundary_active_queue"),
        ("gc", "heap_boundary_parked_queue"),
        ("coroutine", "gc_exposed_failed_lua"),
        ("bytevm", "gc_exposed_slot_sync"),
        ("bytevm", "gc_exposed_tail_clear"),
        ("gc", "gc_exposed_atomic_entry"),
        ("gc", "gc_exposed_atomic_probe"),
        ("coroutine", "heap_boundary_failed_thread"),
        ("coroutine", "require_bridge_explicit_heap"),
        ("bytevm", "require_bridge_explicit_helper"),
        ("vm", "require_bridge_retain_closers"),
        ("debug", "require_bridge_base_throw"),
        ("gc", "require_bridge_root_restore"),
        ("bytevm", "require_bridge_leaf"),
        ("coroutine", "require_bridge_resume_slots"),
        ("coroutine", "require_bridge_resume_stack"),
        ("coroutine", "require_bridge_roots"),
        ("coroutine", "require_bridge_close"),
        ("coroutine", "require_bridge_level"),
        ("bytevm", "failed_callable_arguments"),
        ("bytevm", "failed_call_end"),
        ("bytevm", "failed_call_register_label"),
        ("diagnostics", "failed_call_operand_error"),
    ):
        rust = (ROOT / f"src/{module}.rs").read_text(encoding="utf8")
        marker = rf"^// BEGIN {name}\n(.*?)^// END {name}$"
        blocks = re.findall(marker, model, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError(f"expected one protected peer excerpt for {name}")
        excerpt = "\n".join(line.removeprefix("// ") if line != "//" else ""
                            for line in blocks[0].splitlines())
        if dedent(rust).count(excerpt) != 1 and not any(
            rust.count(indent(excerpt, " " * width)) == 1 for width in (4, 8, 12, 16, 20, 24)
        ):
            raise ValueError(f"review protected peer boundary in {name}")
    for module, branch in (
        ("vm", """        if outcome.is_err() {
            self.retain_loader_closers(&mut closers);
        }
        self.finish_targets(closers, outcome)"""),
        ("bytevm", """        if result.is_err() && !frame.normal_close() {
            // A previous CALL may have published just the argument prefix.
            // Capture the failing instruction's live cells before unwinding.
            if self.debug_state.require_base.is_some()
                && self.debug_state.retry_depth == Some(self.native_depth)
                && self.debug_state.failed.is_some()
                && let Some((function, pc)) = frame.last_instruction()
                && let Some(locals) = self.debug_state.locals.last_mut()
            {
                *locals = frame.failed_locals(pc);
                self.debug_state.byte_line(function, pc);
            }
            self.retain_loader_closers(&mut frame.closers.values);
        }
        frame.close(self, result)"""),
    ):
        if (ROOT / f"src/{module}.rs").read_text().count(branch) != 1:
            raise ValueError("review nested loader ownership on error")
    coroutine = (ROOT / "src/coroutine.rs").read_text(encoding="utf8")
    if (coroutine.count("self.trace_heap_entry(stack, traced, synchronous_library)") != 4
            or coroutine.count("self.trace_heap_entry(stack, traced, true)") != 1):
        raise ValueError("review synchronous heap hook entry and debug slot ownership")
    print("handler activation transfer matches")


def check_loaded_name():
    model = (ROOT / "verification/loaded_name.rs").read_text()
    for module, signature in (
        ("storage", "    pub(super) fn named_entries"),
        ("traceback", "    fn loaded_name"),
        ("traceback", "    pub(in crate::vm) fn display_name"),
        ("stdlib", "pub(crate) fn option_name"),
    ):
        rust = (ROOT / f"src/{module}.rs").read_text()
        name = signature.split()[-1]
        spaces = "    " if signature.startswith(" ") else ""
        pattern = rf"^{re.escape(signature)}(?:<'a>)?\(.*?^{spaces}\}}$"
        methods = re.findall(pattern, rust, re.M | re.S)
        block = rf"^// BEGIN {name}\n(.*?)^// END {name}$"
        excerpts = re.findall(block, model, re.M | re.S)
        if len(methods) != 1 or len(excerpts) != 1:
            raise ValueError(f"expected one definition and model excerpt for {name}")
        excerpt = "\n".join(line.removeprefix("// ") for line in excerpts[0].splitlines())
        if dedent(methods[0]) != excerpt:
            raise ValueError(f"review lookup order, depth and byte handling in {name}")
    print("loaded callback name search and C string boundaries match")


def check_register_fragment():
    source = (ROOT / "src/bytevm.rs").read_text(encoding="utf8")
    opcode = (ROOT / "src/opcode.rs").read_text(encoding="utf8")
    model = (ROOT / "verification/register.rs").read_text(encoding="utf8")
    bridge_return = """        let result = self.run_frame(&mut frame);
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if matches!(result, Ok(ByteExit::Return(_)))
            && self.bridge_entry()
            && let Some(owner) = owner
            && let [.., caller, _] = self.debug_state.locals.as_slice()
        {
            frame.restore_caller(owner, caller);
        }"""
    restore_caller = """    #[cfg(all(feature = "c-host", target_os = "linux"))]
    pub(super) fn restore_caller(&self, owner: usize, caller: &super::locals::Locals) {
        let proto = &self.function.proto;
        let hidden = proto.flags & 1 != 0;
        let fixed = if hidden {
            usize::from(proto.num_params)
        } else {
            0
        };
        with_extra(self.varargs.as_ref(), |extra| {
            let extra = if hidden { extra } else { &[] };
            let window = std::iter::repeat_n(Value::Nil, fixed)
                .chain(extra.iter().cloned())
                .chain(hidden.then_some(Value::Function(owner)))
                .chain(self.regs.iter().map(|cell| cell.borrow().clone()));
            caller.restore_call_window(owner, window);
        });
    }"""
    heap_return = """                    #[cfg(all(feature = "c-host", target_os = "linux"))]
                    if matches!(exit, ByteExit::Return(_))
                        && self.bridge_entry()
                        && let Some(owner) = frame.owner
                    {
                        if let Some(Activation::Lua(parent)) = stack.last()
                            && let Some((_, pc)) = parent.last_instruction()
                        {
                            frame.restore_caller(owner, &parent.failed_locals(pc));
                        } else if stack.is_empty()
                            && self.threads.yield_depth != Some(self.depth + 1)
                            && let [.., caller, _] = self.debug_state.locals.as_slice()
                        {
                            frame.restore_caller(owner, caller);
                        }
                    }"""
    hook_window = """    pub(super) fn restore_hook_window(&self, owner: usize, frame: &Self, limit: usize) {
        let fixed = usize::from(frame.hidden_fixed.unwrap_or(0));
        with_extra(frame.extra.as_ref(), |extra| {
            let hidden = frame.hidden_fixed.is_some();
            let extra = if hidden { extra } else { &[] };
            let window = std::iter::repeat_n(Value::Nil, fixed)
                .chain(extra.iter().cloned())
                .chain(hidden.then_some(Value::Function(owner)))
                .chain(
                    frame
                        .bindings
                        .iter()
                        .take(limit)
                        .map(|(_, cell)| cell.borrow().clone()),
                );
            self.restore_call_window(owner, window);
        });
    }"""
    hook_transfer = """        let result = self.hook(event);
        if let (Some(old), Some(p)) = (previous, self.debug_state.sites.last_mut()) {
            p.position = old;
        }
        #[cfg(all(feature = "c-host", target_os = "linux"))]
        if returning
            && lua
            && result.is_ok()
            && self.bridge_entry()
            && let Some(regs) = registers
            && let Some(Value::Function(owner)) = self.debug_state.stack.last()
            && let [.., caller, frame] = self.debug_state.locals.as_slice()
        {
            let limit = register_top.unwrap_or(base + count).min(regs.len());
            caller.restore_hook_window(*owner, frame, limit);
        }"""
    if ((ROOT / "src/locals.rs").read_text(encoding="utf8").count(hook_window) != 1
            or (ROOT / "src/debug.rs").read_text(encoding="utf8").count(hook_transfer) != 1):
        raise ValueError("review loader return hook projection")
    bridge_window = """    pub(super) fn restore_call_window(&self, owner: usize, child: impl Iterator<Item = Value>) {
        use crate::opcode::{Instruction, Opcode};
        let Some(view) = &self.view else { return };
        let Some(&word) = view.function.proto.code.get(view.pc) else {
            return;
        };
        let ins = Instruction(word);
        let a = ins.a();
        if !matches!(ins.opcode(), Ok(Opcode::Call))
            || a != view.limit
            || !view
                .regs
                .get(a)
                .is_some_and(|cell| matches!(*cell.borrow(), Value::Function(id) if id == owner))
        {
            return;
        }
        for (dst, value) in view.regs[a + 1..].iter().zip(child) {
            dst.replace(value);
        }
    }"""
    bridge_extra = """pub(super) fn with_extra<T>(extra: Option<&Extra>, read: impl FnOnce(&[Value]) -> T) -> T {
    match extra {
        Some(values) => read(&values.borrow()),
        None => read(&[]),
    }
}"""
    locals_source = (ROOT / "src/locals.rs").read_text(encoding="utf8")
    if (source.count(bridge_return) != 1 or source.count(restore_caller) != 1
            or (ROOT / "src/coroutine.rs").read_text().count(heap_return) != 1
            or locals_source.count(bridge_window) != 1
            or locals_source.count(bridge_extra) != 1):
        raise ValueError("review loader call register window restoration")
    # Both interpreters must fetch the current slots, including hook edits.
    ast = (ROOT / "src/vm.rs").read_text(encoding="utf8")
    slots = """control = crate::numeric_loop::Control::from_slots([
                        scope.bindings[base].1.borrow().clone(),
                        scope.bindings[base + 1].1.borrow().clone(),
                        scope.bindings[base + 2].1.borrow().clone(),
                    ]);
                    let active = control.advance()?;"""
    advance = """Opcode::Forloop => {
                    let mut control = crate::numeric_loop::Control::from_slots([
                        r.read(a)?,
                        r.read(a + 1)?,
                        r.read(a + 2)?,
                    ]);
                    if control.advance()? {
                        r.write(a, control.counter)?;
                        r.write(a + 2, control.index)?;
                        r.jump(-(ins.bx() as i64))?;
                    }
                }"""
    if ast.count(slots) != 1 or source.count(advance) != 1:
        raise ValueError("review live numeric loop slot order and writeback")
    # The model uses only a subset of the opcode enum and omits const
    # evaluation. Compare the discriminants and operand method bodies.
    names = re.findall(r'^    (\w+) => "[A-Z0-9]+",$', opcode, re.M)
    tags = re.findall(r"^            (\d+) => Ok\(Opcode::(\w+)\),$", model, re.M)
    if (len(names) != 85 or names[46:49] != ["Mmbin", "Mmbini", "Mmbink"]
            or names[84] != "Extraarg"):
        raise ValueError("opcode list changed")
    constants = (ROOT / "verification/fragments/constants.rs").read_text(encoding="utf8")
    wire = re.findall(r"(\w+) = (\d+)", constants.split("enum Wire {", 1)[-1].split("}", 1)[0])
    if wire != [(names[tag], str(tag)) for tag in (3, 4, 55, 69, 70, 71, 72, 75, 84)]:
        raise ValueError("constant and return proof wire projection changed")
    # Each variant must occur exactly once in the decoder contract and
    # once in its executable body, at the same wire discriminant.
    variants = re.findall(r"enum Opcode \{([^}]+)\}", model)
    if len(variants) != 1:
        raise ValueError("expected one register proof opcode enum")
    expected = [name.strip() for name in variants[0].split(",") if name.strip()]
    if sorted(name for _, name in tags) != sorted(expected * 2):
        raise ValueError("register proof wire tag coverage mismatch")
    bindings = ["Getupval", "Setupval", "Gettabup", "Gettable", "Geti",
                "Getfield", "Settabup", "Settable", "Seti", "Setfield"]
    if names[9:19] != bindings or names[20] != "SelfOp":
        raise ValueError("binding model wire numbers changed")
    if names[68:73] != ["Call", "Tailcall", "Return", "Return0", "Return1"]:
        raise ValueError("call model wire numbers changed")
    if names[26:28] != ["Powk", "Divk"] or names[38:40] != ["Pow", "Div"]:
        raise ValueError("numeric model wire numbers changed")
    if names[53] != "Concat" or names[76] != "Tforcall":
        raise ValueError("string or iterator model wire number changed")
    if names[79:84] != ["Closure", "Vararg", "Getvarg", "Errnnil", "Varargprep"]:
        raise ValueError("closure or variadic wire numbers changed")
    # The fallback model produces an index into the runtime event list.
    helpers = re.findall(r"fn arithmetic_helper\(.*?^    \}", source, re.M | re.S)
    if len(helpers) != 1:
        raise ValueError("expected one arithmetic helper")
    order = re.findall(r"let original = \[(.*?)\];", helpers[0], re.S)
    events = ["+", "-", "*", "%", "^", "/", "//", "&", "|", "~", "<<", ">>"]
    codegen = (ROOT / "src/codegen.rs").read_text(encoding="utf8")
    mapping = re.findall(r"^    fn arithmetic\(.*?^    \}", codegen, re.M | re.S)
    expected = [f'            "{op}" => {event},' for event, op in enumerate(events, 6)]
    if (len(mapping) != 1 or mapping[0].splitlines()[2:-3] != expected
            or names[34:46] != ["Add", "Sub", "Mul", "Mod", "Pow", "Div",
                                "Idiv", "Band", "Bor", "Bxor", "Shl", "Shr"]):
        raise ValueError("compiler arithmetic event order changed")
    if (len(order) != 1 or re.findall(r'"([^"]+)"', order[0]) != events
            or helpers[0].count(".checked_sub(6)") != 1):
        raise ValueError("arithmetic fallback event order changed")
    meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
    fallback = re.findall(r"fn prepare_binary_fallback\(.*?^    \}", meta, re.M | re.S)
    methods = ("add", "sub", "mul", "mod", "pow", "div", "idiv",
               "band", "bor", "bxor", "shl", "shr")
    if len(fallback) != 1:
        raise ValueError("expected one binary fallback")
    for op, method in zip(events, methods, strict=True):
        if fallback[0].splitlines().count(f'            "{op}" => "__{method}",') != 1:
            raise ValueError(f"binary method changed for {op}")
    priority = """let Some(f) = self
            .metamethod(&a, event)
            .or_else(|| self.metamethod(&b, event))"""
    if fallback[0].count(priority) != 1:
        raise ValueError("binary metamethod priority changed")
    if names[19] != "Newtable" or names[78] != "Setlist":
        raise ValueError("constructor wire numbers changed")
    for tag, name in tags:
        if names[int(tag)] != name:
            raise ValueError(f"wrong wire tag for {name}")
    ops = (ROOT / "src/ops.rs").read_text(encoding="utf8")
    for text in (ops, model):
        if text.count("    !matches!(v, Nil | Bool(false))\n") != 1:
            raise ValueError("register proof truth test mismatch")
    flow = (ROOT / "verification/flow.rs").read_text(encoding="utf8")
    projected = re.findall(r"^            (\d+) => Ok\(Opcode::(\w+)\),$", flow, re.M)
    expected_flow = ("Jmp", "Mmbin", "Mmbini", "Mmbink", "Call", "Tailcall", "Return",
                     "Tforloop", "Setlist", "Vararg", "Varargprep", "Extraarg")
    if (sorted(name for _, name in projected) != sorted(expected_flow * 2)
            or any(names[int(tag)] != name for tag, name in projected)):
        raise ValueError("open-list proof wire projection changed")
    for field in ("a", "b", "c", "vb", "vc", "bx", "ax", "sbx", "sj", "sc", "sb", "k"):
        rust = re.findall(rf"^    pub const fn {field}\(self\) -> (\w+) \{{\n(.*?)^    \}}$", opcode, re.M | re.S)
        proof = re.findall(rf"^    fn {field}\(self\) -> \(\w+:(\w+)\)\n.*?^    \{{\n(.*?)^    \}}$", model, re.M | re.S)
        if len(rust) != 1 or rust != proof:
            raise ValueError(f"register proof: {field} mismatch")
        if field in ("a", "b", "c", "vb", "bx", "ax", "sj"):
            accessor = re.findall(rf"^    fn {field}\(self\) -> \(\w+:(\w+)\)\n.*?^    \{{\n(.*?)^    \}}$", flow, re.M | re.S)
            if rust != accessor:
                raise ValueError(f"flow proof: {field} mismatch")

    # Compare full selected match arms after removing common indentation.
    # The proof supplies simplified frame accessors, not the Rc/RefCell heap.
    for name in ("Move", "Loadi", "Loadk", "Loadkx", "Loadfalse", "Jmp", "Test", "Tforloop"):
        def arm(text, spaces):
            pad = " " * spaces
            pattern = rf"^{pad}Opcode::{name}\b[^\n]*?=> (?:\{{\n.*?^{pad}\}}|[^\n]+,)$"
            matches = re.findall(pattern, text, re.M | re.S)
            if len(matches) != 1:
                raise ValueError(f"expected one {name} dispatch arm")
            return dedent(matches[0])

        if arm(source, 16) != arm(model, 8):
            raise ValueError(f"register proof: {name} dispatch mismatch")
    unary_arm = """                Opcode::Unm | Opcode::Bnot | Opcode::Not | Opcode::Len => {
                    let op = match name {
                        Opcode::Unm => "-",
                        Opcode::Bnot => "~",
                        Opcode::Not => "not",
                        _ => "#",
                    };
                    let operation = self
                        .prepare_unary(op, r.read(b)?)
                        .map_err(|err| self.register_error(r, b, err))?;
                    if let Some(step) = r.evaluate_visible(
                        operation,
                        Destination::Register(a),
                        &mut self.debug_state,
                    )? {
                        return Ok(step);
                    }
                }"""
    prepare_unary = """    pub(super) fn prepare_unary(&self, op: &str, value: Value) -> Result<Operation> {
        if matches!(
            (op, &value),
            ("#", Value::Bytes(_)) | ("-", Value::Int(_) | Value::Float(_))
        ) || (op == "~" && integer_operand(&value))
        {
            return unary(op, value).map(Operation::Ready);
        }
        let event = match op {
            "#" => "__len",
            "-" => "__unm",
            "~" => "__bnot",
            _ => return unary(op, value).map(Operation::Ready),
        };
        if let Some(method) = self.metamethod(&value, event) {
            return Ok(Operation::Call(
                method,
                vec![value.clone(), value],
                &event[2..],
            ));
        }
        match (op, value) {
            ("#", Value::Table(id)) => Ok(Value::Int(self.len(id))),
            ("-", Value::Bytes(_)) => Err("attempt to perform arithmetic on a string value".into()),
            ("~", Value::Bytes(_)) => {
                Err("attempt to perform bitwise operation on a string value".into())
            }
            (_, v @ (Value::Table(_) | Value::Userdata(_) | Value::UpvalueId(_))) => {
                unary(op, v.clone()).map_err(|err| self.operand_message(err, &v))
            }
            (_, v) => unary(op, v),
        }
        .map(Operation::Ready)
    }"""
    ready_path = """    fn evaluate_visible(
        &mut self,
        op: Operation,
        dest: Destination,
        debug: &mut super::debug::DebugState,
    ) -> Result<Option<Step>> {
        if let Operation::Call(_, _, event) = &op {
            // Metamethods run above the caller frame, except CONCAT
            // which uses the current right edge of its shrinking run.
            let pair = match (&dest, *event) {
                (Destination::Register(left), "concat") => Some(*left),
                _ => None,
            };
            let (pc, limit) =
                metamethod_site(self.pc, usize::from(self.function.proto.max_stack), pair);
            if let Some(locals) = debug.locals.last_mut() {
                locals.registers(&self.function, pc, &self.regs, self.varargs.as_ref(), limit);
            }
            debug.byte_line(self.function.clone(), pc);
        }
        self.evaluate(op, dest)
    }

    fn evaluate(&mut self, op: Operation, dest: Destination) -> Result<Option<Step>> {
        match op {
            Operation::Ready(v) => {
                self.complete(dest, v)?;
                Ok(None)
            }
            Operation::Call(f, args, event) => {
                self.suspension.waiting = Some(dest);
                Ok(Some(Step::Call(f, args, Some((event, "metamethod")))))
            }
        }
    }"""
    meta = (ROOT / "src/meta.rs").read_text(encoding="utf8")
    ops = (ROOT / "src/ops.rs").read_text(encoding="utf8")
    validate = (ROOT / "src/validate.rs").read_text(encoding="utf8")
    if (source.count(unary_arm) != 1 or source.count(ready_path) != 1
            or meta.count(prepare_unary) != 1
            or source.count("Destination::Register(reg) => self.write(reg, value),") != 1
            or source.count("self.reg(n)?.replace(v);") != 1
            or source.count("Ok(self.reg(n)?.borrow().clone())") != 1
            or source.count("let ins = r.fetch()?;") != 1
            or ops.count('("not", v) => Ok(Bool(!truth(&v))),') != 1
            or ops.count("!matches!(v, Nil | Bool(false))") != 1
            or validate.count("Move | Unm | Bnot | Not | Len | Geti => {\n            reg(a)?;\n            reg(b)?;") != 1
            or model.count("Opcode::Not => r.write(a,Bool(!truth(&r.read(b)?)))?,") != 1):
        raise ValueError("review register NOT validation, truth conversion and ready result")
    stdlib = (ROOT / "src/stdlib.rs").read_text(encoding="utf8")
    if (meta.count("fn integer_operand(v: &Value) -> bool {\n    match v {\n        Value::Int(_) => true,") != 1
            or ops.count('("#", Bytes(b)) => Ok(Int(b.len() as i64)),') != 1
            or ops.count('("~", v) => Ok(Int(!bit_operand(&v)?)),') != 1
            or ops.count('("-", Int(x)) => Ok(Int(x.wrapping_neg())),') != 1
            or ops.count("fn bit_operand(value: &Value) -> Result<i64, String> {\n    integer(value).map_err(|err| {") != 1
            or stdlib.count("Int(_) | Float(_) => Some(value.clone()),") != 1
            or stdlib.count("pub(crate) fn integer(value: &Value) -> Result<i64, String> {\n    match numeric(value) {\n        Some(Int(n)) => Ok(n),") != 1):
        raise ValueError("review primitive register UNM, BNOT and LEN")
    arithmetic_dispatch = """                    let op =
                        arithmetic(name).ok_or_else(|| format!("unsupported opcode {name:?}"))?;
                    let lhs = r.read(b)?;
                    let rhs = if matches!(
                        name,
                        Opcode::Addk
                            | Opcode::Subk
                            | Opcode::Mulk
                            | Opcode::Modk
                            | Opcode::Powk
                            | Opcode::Divk
                            | Opcode::Idivk
                            | Opcode::Bandk
                            | Opcode::Bork
                            | Opcode::Bxork
                    ) {
                        r.constant(c)?
                    } else if matches!(name, Opcode::Addi | Opcode::Shli | Opcode::Shri) {
                        Value::Int(ins.sc())
                    } else {
                        r.read(c)?
                    };
                    let helper = fetch_arithmetic(&p.code, &mut r.pc)?;
                    if let Some(value) = primitive_math(name, &lhs, &rhs) {
                        r.write(a, value)?;
                        continue;
                    }
                    // Lua skips MMBIN only if the primitive opcode succeeded.
                    // A count hook can change the operands before the helper,
                    // so read them from its register fields again afterwards.
                    let primitive = super::meta::numeric_primitive(op, &lhs, &rhs);
                    let helper_hook = self.debug_state.hook_enabled && !primitive;
                    if helper_hook {
                        if let Some(locals) = self.debug_state.locals.last_mut() {
                            locals.registers(&f, r.pc - 1, &r.regs, extra, r.regs.len());
                        }
                        self.line_hook(&f, r.pc - 1)?;
                        if std::mem::take(&mut self.debug_state.hook_yield) {
                            return Ok(r.suspension.pause_hook(Pause::Arithmetic(helper, a)));
                        }
                    }
                    let value = if !primitive
                        && (helper_hook
                            || self.raw_metatable(&lhs).is_some()
                            || self.raw_metatable(&rhs).is_some())
                    {
                        self.arithmetic_helper(r, helper)?
                    } else if name == Opcode::Shli {
                        self.prepare_binary(op, rhs, lhs)
                            .map_err(|err| self.arithmetic_error(r, helper, err))?
                    } else {
                        self.prepare_binary(op, lhs, rhs)
                            .map_err(|err| self.arithmetic_error(r, helper, err))?
                    };
                    if let Some(step) =
                        r.evaluate_visible(value, Destination::Register(a), &mut self.debug_state)?
                    {
                        return Ok(step);
                    }"""
    arithmetic_names = """fn arithmetic(op: Opcode) -> Option<&'static str> {
    Some(match op {
        Opcode::Add | Opcode::Addi | Opcode::Addk => "+",
        Opcode::Sub | Opcode::Subk => "-",
        Opcode::Mul | Opcode::Mulk => "*",
        Opcode::Mod | Opcode::Modk => "%",
        Opcode::Pow | Opcode::Powk => "^",
        Opcode::Div | Opcode::Divk => "/",
        Opcode::Idiv | Opcode::Idivk => "//",
        Opcode::Band | Opcode::Bandk => "&",
        Opcode::Bor | Opcode::Bork => "|",
        Opcode::Bxor | Opcode::Bxork => "~",
        Opcode::Shl | Opcode::Shli => "<<",
        Opcode::Shr | Opcode::Shri => ">>",
        _ => return None,
    })
}"""
    arithmetic_fast_path = """fn primitive_math(op: Opcode, lhs: &Value, rhs: &Value) -> Option<Value> {
    primitive_math_with_mul(op, lhs, rhs, <f64 as std::ops::Mul>::mul)
}

// Keep the multiplication primitive separate so the verifier can check
// the VM's operand and result transport for an arbitrary binary64 product.
#[inline]
fn primitive_math_with_mul(
    op: Opcode,
    lhs: &Value,
    rhs: &Value,
    multiply: impl FnOnce(f64, f64) -> f64,
) -> Option<Value> {
    use Opcode::{Add, Addi, Addk, Mul, Mulk, Sub, Subk};
    use Value::{Float, Int};
    let (x, y) = match (lhs, rhs) {
        (Int(x), Int(y)) => return primitive_integer(op, *x, *y).map(Int),
        (Int(x), Float(y)) => (*x as f64, *y),
        (Float(x), Int(y)) => (*x, *y as f64),
        (Float(x), Float(y)) => (*x, *y),
        _ => return None,
    };
    Some(Float(match op {
        Add | Addi | Addk => x + y,
        Sub | Subk => x - y,
        Mul | Mulk => multiply(x, y),
        _ => return None,
    }))
}"""
    arithmetic_helper = """fn fetch_arithmetic(code: &[u32], pc: &mut usize) -> Result<Instruction> {
    let helper = fetch_word(code, pc).ok_or("missing instruction")?;
    if !matches!(
        helper.opcode()?,
        Opcode::Mmbin | Opcode::Mmbini | Opcode::Mmbink
    ) {
        return Err("arithmetic opcode missing metamethod instruction".into());
    }
    Ok(helper)
}"""
    arithmetic_numeric = """pub(super) fn numeric_primitive(op: &str, a: &Value, b: &Value) -> bool {
    if matches!(op, "&" | "|" | "~" | "<<" | ">>") {
        integer_operand(a) && integer_operand(b)
    } else {
        matches!(a, Value::Int(_) | Value::Float(_)) && matches!(b, Value::Int(_) | Value::Float(_))
    }
}"""
    arithmetic_bitwise = """            return Ok(Int(match op {
                "&" => x & y,
                "|" => x | y,
                "~" => x ^ y,
                "<<" => shift(x, y),
                _ => shift(x, y.wrapping_neg()),
            }));
        }"""
    arithmetic_integer = """    let x = numeric(&a).ok_or_else(|| invalid(op, &a))?;
    let y = numeric(&b).ok_or_else(|| invalid(op, &b))?;
    if let (Int(i), Int(j)) = (&x, &y) {
        match op {
            "+" => return Ok(Int(i.wrapping_add(*j))),
            "-" => return Ok(Int(i.wrapping_sub(*j))),
            "*" => return Ok(Int(i.wrapping_mul(*j))),
            "//" => return Ok(Int(div_rem(*i, *j)?.0)),
            "%" if *j == 0 => return Err("attempt to perform 'n%0'".into()),
            "%" => return Ok(Int(div_rem(*i, *j)?.1)),
            _ => {}
        }
    }"""
    arithmetic_div_rem = """fn div_rem(a: i64, b: i64) -> Result<(i64, i64), String> {
    floor_pair(a, b).ok_or_else(|| "attempt to divide by zero".into())
}"""
    arithmetic_ready = """        if numeric_primitive(op, &a, &b)
            || (matches!(op, "<" | "<=" | ">" | ">=")
                && matches!((&a, &b), (Value::Bytes(_), Value::Bytes(_))))
            || (!matches!((&a, &b), (Value::Bytes(_), _) | (_, Value::Bytes(_)))
                && self.raw_metatable(&a).is_none()
                && self.raw_metatable(&b).is_none())
        {
            return binary(op, a, b).map(Operation::Ready);
        }"""
    arithmetic_validation = """        Addi | Shli | Shri | Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork
        | Bxork | Add | Sub | Mul | Mod | Pow | Div | Idiv | Band | Bor | Bxor | Shl | Shr => {
            reg(a)?;
            reg(b)?;
            let helper = if matches!(name, Addi | Shli | Shri) {
                require(p, next, Mmbini)?
            } else if matches!(
                name,
                Addk | Subk | Mulk | Modk | Powk | Divk | Idivk | Bandk | Bork | Bxork
            ) {
                // Lua's op_bitwiseK reads the integer payload directly.
                // Even an integral float has the wrong representation.
                match constant(c)? {
                    Constant::Int(_) => {}
                    Constant::Float(_) if !matches!(name, Bandk | Bork | Bxork) => {}
                    Constant::Float(_) => return Err("expected integer constant".into()),
                    _ => return Err("expected numeric constant".into()),
                }
                let helper = require(p, next, Mmbink)?;
                constant(helper.b())?;
                helper
            } else {
                reg(c)?;
                let helper = require(p, next, Mmbin)?;
                reg(helper.b())?;
                helper
            };
            reg(helper.a())?;
            check_helper(name, ins, helper)?;
        }"""
    if (source.count(arithmetic_dispatch) != 1
            or source.count(arithmetic_names) != 1
            or source.count(arithmetic_fast_path) != 1
            or source.count(arithmetic_helper) != 1
            or meta.count(arithmetic_numeric) != 1
            or ops.count(arithmetic_bitwise) != 1
            or ops.count(arithmetic_integer) != 1
            or ops.count(arithmetic_div_rem) != 1
            or meta.count(arithmetic_ready) != 1 or validate.count(arithmetic_validation) != 1
            or opcode.count("pub const fn sc(self) -> i64 {\n        self.c() as i64 - 127") != 1):
        raise ValueError("review integer binary register selection, helper consumption and result")
    conditional_dispatch = """                Opcode::Test | Opcode::Testset => {
                    let value = r.read(if name == Opcode::Test { a } else { b })?;
                    if truth(&value) != ins.k() {
                        r.jump(1)?;
                    } else {
                        if name == Opcode::Testset {
                            r.write(a, value)?;
                        }
                        r.next_jump()?;
                    }
                }
                Opcode::Eq
                | Opcode::Lt
                | Opcode::Le
                | Opcode::Eqk
                | Opcode::Eqi
                | Opcode::Lti
                | Opcode::Lei
                | Opcode::Gti
                | Opcode::Gei => {
                    let op = match name {
                        Opcode::Lt | Opcode::Lti => "<",
                        Opcode::Le | Opcode::Lei => "<=",
                        Opcode::Gti => ">",
                        Opcode::Gei => ">=",
                        _ => "==",
                    };
                    let rhs = match name {
                        Opcode::Eqk => r.constant(b)?,
                        Opcode::Eq | Opcode::Lt | Opcode::Le => r.read(b)?,
                        _ if c != 0 => Value::Float(ins.sb() as f64),
                        _ => Value::Int(ins.sb()),
                    };
                    let operation = self.prepare_binary(op, r.read(a)?, rhs)?;
                    if let Some(step) = r.evaluate_visible(
                        operation,
                        Destination::Test(ins.k()),
                        &mut self.debug_state,
                    )? {
                        return Ok(step);
                    }
                }"""
    conditional_destination = """            Destination::Test(expected) if truth(&value) != expected => self.jump(1),
            Destination::Test(_) => self.next_jump(),"""
    conditional_jump = """fn paired_jump(code: &[u32], pc: &mut usize) -> Result<()> {
    let branch = fetch_word(code, pc).ok_or("missing instruction")?;
    if branch.opcode()? != Opcode::Jmp {
        return Err("expected conditional jump".into());
    }
    jump_pc(pc, code.len(), branch.sj())
}"""
    conditional_frame = """    fn next_jump(&mut self) -> Result<()> {
        paired_jump(&self.function.proto.code, &mut self.pc)
    }

    fn jump(&mut self, offset: i64) -> Result<()> {
        jump_pc(&mut self.pc, self.function.proto.code.len(), offset)
    }"""
    conditional_validation = """        Eq | Lt | Le | Eqk | Eqi | Lti | Lei | Gti | Gei | Test | Testset => {
            reg(a)?;
            if matches!(name, Eq | Lt | Le | Testset) {
                reg(b)?;
            } else if name == Eqk {
                constant(b)?;
            }
            require(p, next, Jmp)?;
        }"""
    conditional_equality = """fn equal(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Int(n), Float(x)) | (Float(x), Int(n)) => exact_int(*x) == Some(*n),
        _ => a == b,
    }
}"""
    conditional_operations = """        "==" => return Ok(Bool(equal(&a, &b))),
        "~=" => return Ok(Bool(!equal(&a, &b))),
        "<" | "<=" => return Ok(Bool(less(&a, &b)? || (op == "<=" && equal(&a, &b)))),
        ">" | ">=" => return Ok(Bool(less(&b, &a)? || (op == ">=" && equal(&a, &b)))),"""
    conditional_primitive_eq = """            "==" | "~="
                if a == b
                    || !matches!(
                        (&a, &b),
                        (Value::Table(_), Value::Table(_))
                            | (Value::Userdata(_), Value::Userdata(_))
                    ) =>
            {
                return binary(op, a, b).map(Operation::Ready);
            }"""
    arith_condition_ready = """        if numeric_primitive(op, &a, &b)
            || (matches!(op, "<" | "<=" | ">" | ">=")
                && matches!((&a, &b), (Value::Bytes(_), Value::Bytes(_))))
            || (!matches!((&a, &b), (Value::Bytes(_), _) | (_, Value::Bytes(_)))
                && self.raw_metatable(&a).is_none()
                && self.raw_metatable(&b).is_none())
        {
            return binary(op, a, b).map(Operation::Ready);
        }"""
    stdlib = (ROOT / "src/stdlib.rs").read_text(encoding="utf8")
    if (source.count(conditional_dispatch) != 1
            or source.count(conditional_destination) != 1
            or source.count(conditional_jump) != 1
            or source.count(conditional_frame) != 1
            or validate.count(conditional_validation) != 1
            or ops.count(conditional_equality) != 1
            or ops.count(conditional_operations) != 1
            or meta.count(conditional_primitive_eq) != 1
            or meta.count(arith_condition_ready) != 1
            or arith_condition_ready.count("return binary(op, a, b).map(Operation::Ready);") != 1
            or opcode.count("pub const fn sb(self) -> i64 {\n        self.b() as i64 - 127") != 1):
        raise ValueError("review register comparisons and conditional JMP")
    load_dispatch = """                Opcode::Loadi => r.write(a, Value::Int(ins.sbx()))?,
                Opcode::Loadf => r.write(a, Value::Float(ins.sbx() as f64))?,
                Opcode::Loadk => r.write(a, r.constant(ins.bx())?)?,
                Opcode::Loadkx => {
                    let idx = r.extra()?;
                    r.write(a, r.constant(idx)?)?;
                }
                Opcode::Loadfalse | Opcode::Loadtrue | Opcode::Lfalseskip => {
                    r.write(a, Value::Bool(name == Opcode::Loadtrue))?;
                    if name == Opcode::Lfalseskip {
                        r.jump(1)?;
                    }
                }
                Opcode::Loadnil => {
                    for i in a..=a + b {
                        r.write(i, Value::Nil)?;
                    }
                }"""
    load_extra = """fn fetch_extra(code: &[u32], pc: &mut usize) -> Result<usize> {
    let word = fetch_word(code, pc).ok_or("missing instruction")?;
    if word.opcode()? != Opcode::Extraarg {
        return Err("expected EXTRAARG".into());
    }
    Ok(word.ax())
}"""
    load_frame_extra = """    fn extra(&mut self) -> Result<usize> {
        fetch_extra(&self.function.proto.code, &mut self.pc)
    }"""
    load_pool = """    fn constant(&self, n: usize) -> Result<Value> {
        Ok(
            match self
                .function
                .proto
                .constants
                .get(n)
                .ok_or("invalid constant index")?
            {
                Constant::Nil => Value::Nil,
                Constant::Bool(b) => Value::Bool(*b),
                Constant::Int(i) => Value::Int(*i),
                Constant::Float(f) => Value::Float(*f),
                Constant::Bytes(s) => Value::Bytes(s.clone()),
            },
        )
    }"""
    load_validation = """        Loadi | Loadf | Loadfalse | Loadtrue | Tbc => reg(a)?,
        Loadk => {
            reg(a)?;
            constant(ins.bx())?;
        }
        Loadkx => {
            reg(a)?;
            constant(require(p, next, Extraarg)?.ax())?;
        }
        Loadnil => span(a, b + 1)?,
        Lfalseskip => {
            reg(a)?;
            if require(p, next, Loadtrue)?.a() != a {
                return Err("boolean result uses different registers".into());
            }
        }"""
    if (source.count(load_dispatch) != 1
            or source.count(load_extra) != 1
            or source.count(load_frame_extra) != 1
            or source.count(load_pool) != 1
            or validate.count(load_validation) != 1):
        raise ValueError("review register loads, pool conversion and literal PC advancement")
    numeric_loop = (ROOT / "src/numeric_loop.rs").read_text(encoding="utf8")
    register_loop = (ROOT / "src/register_loop.rs").read_text(encoding="utf8")
    for_prepare = """                Opcode::Forprep => {
                    if let Some(control) = crate::numeric_loop::Control::prepare(
                        r.read(a)?,
                        r.read(a + 1)?,
                        r.read(a + 2)?,
                    )
                    .map_err(|err| {
                        let mut prefix = self.instruction_prefix(r);
                        if prefix.is_none() && r.function.proto.source.is_none() {
                            prefix = Some(b"?:?: ".to_vec());
                        }
                        self.for_error(prefix, err)
                    })? {
                        r.write(a, control.counter)?;
                        r.write(a + 1, control.step)?;
                        r.write(a + 2, control.index)?;
                        register_loop::accelerate(self, r, a, ins.bx())?;
                    } else {
                        r.jump(ins.bx() as i64 + 1)?;
                    }
                }"""
    for_control = """    pub fn from_slots([counter, step, index]: [Value; 3]) -> Self {
        Self {
            counter,
            step,
            index,
        }
    }

    pub fn prepare(
        initial: Value,
        limit: Value,
        step: Value,
    ) -> Result<Option<Self>, crate::ops::ForError> {
        let (index, limit, step) = crate::ops::numeric_for(initial, limit, step)?;
        let counter = match (&index, limit, &step) {
            (Int(start), bound, Int(delta)) => {
                let end = match bound {
                    Int(i) => i,
                    Float(f) => {
                        let Some(end) = float_limit(f, *delta > 0) else {
                            return Ok(None);
                        };
                        end
                    }
                    _ => return Err(crate::ops::ForError::InvalidLimit),
                };
                let Some(remaining) = integer_remaining(*start, end, *delta) else {
                    return Ok(None);
                };
                Int(remaining as i64)
            }
            (Float(x), Float(end), Float(delta)) => {
                if if *delta > 0.0 { end < *x } else { *x < end } {
                    return Ok(None);
                }
                Float(end)
            }
            _ => return Err(crate::ops::ForError::InvalidLoop),
        };
        Ok(Some(Self {
            counter,
            step,
            index,
        }))
    }"""
    for_control_advance = """    pub fn advance(&mut self) -> Result<bool, String> {
        match (&mut self.counter, &self.step, &mut self.index) {
            (Int(count), Int(delta), Int(x)) => {
                let Some((remaining, next)) = integer_next(*count as u64, *x, *delta) else {
                    return Ok(false);
                };
                *count = remaining as i64;
                *x = next;
            }"""
    for_numeric_conversion = """    if matches!((&initial, &step), (Int(_), Int(_))) {
        if matches!(step, Int(0)) {
            return Err(ForError::ZeroStep);
        }
        let bound = number(&limit).ok_or(ForError::Limit(limit))?;
        return Ok((initial, bound, step));
    }
    let bound = to_float(&limit).ok_or(ForError::Limit(limit))?;
    let delta = to_float(&step).ok_or(ForError::Step(step))?;"""
    for_validate = """        Forprep => {
            span(a, 3)?;
            let tail = require(p, next + ins.bx(), Forloop)?;
            if !loop_matches(ins, tail, false) {
                return Err("numeric loop uses different registers".into());
            }
        }"""
    for_tail_validate = """        Forloop | Tforloop => {
            span(a, if name == Forloop { 3 } else { 4 })?;
            loop_header(p, pc, ins, name == Tforloop)?;"""
    for_acceleration_guard = """pub(super) fn accelerate(vm: &mut Lua, r: &Frame, a: usize, len: usize) -> Result<()> {
    if vm.budget.is_some()
        || vm.debug_state.hook_enabled
        || vm.collector.due()
        || vm.depth >= 16
        || vm.test_heap.is_some()
        // Both ordinary and suspendable frames now have closure owners.
        // A host can also resume thread zero. Its yield depth stays set.
        || vm.threads.current != 0
        || vm.threads.yield_depth.is_some()
        || !vm.upvalue_ids.joined.is_empty()
        || r.top.is_some()
    {
        return Ok(());
    }"""
    if (source.count(for_prepare) != 1
            or numeric_loop.count(for_control) != 1
            or numeric_loop.count(for_control_advance) != 1
            or ops.count(for_numeric_conversion) != 1
            or validate.count(for_validate) != 1
            or validate.count(for_tail_validate) != 1
            or register_loop.count(for_acceleration_guard) != 1):
        raise ValueError("review scalar numeric FORPREP and FORLOOP dispatch")
    tbc_dispatch = """                Opcode::Tbc => {
                    let pc = (r.pc - 1) as u32;
                    let name = p
                        .debug
                        .active_locals(pc)
                        .nth(a)
                        .and_then(|v| v.name.as_deref())
                        .unwrap_or(b"?");
                    let cell = r.regs.get(a).ok_or("invalid register")?;
                    r.closers.add(
                        self,
                        a,
                        cell,
                        &cell.borrow(),
                        &String::from_utf8_lossy(name),
                    )?;
                }"""
    errnnil_dispatch = """                Opcode::Errnnil if r.read(a)? != Value::Nil => {
                    return Err("global already defined".into());
                }
                Opcode::Errnnil => {}"""
    errnnil_validate = """        Errnnil => {
            reg(a)?;
            if ins.bx() != 0 {
                string(ins.bx() - 1)?;
            }
        }"""
    if (source.count(tbc_dispatch) != 1 or source.count(errnnil_dispatch) != 1
            or validate.count(errnnil_validate) != 1
            or validate.count("Loadi | Loadf | Loadfalse | Loadtrue | Tbc => reg(a)?,") != 1):
        raise ValueError("review register close admission and non-nil error dispatch")
    scalar_emit = """    fn emit(&mut self, op: Op, a: usize, b: usize, c: usize) -> Result<()> {
        self.emit_k(op, a, b, c, false)
    }

    fn emit_k(&mut self, op: Op, a: usize, b: usize, c: usize, k: bool) -> Result<()> {
        self.proto
            .code
            .push(Instruction::abc_op(op, byte(a)?, byte(b)?, byte(c)?, k).0);
        Ok(())
    }"""
    scalar_operand = """    fn operand(&mut self, expr: &Expr, next: &mut usize) -> Result<usize> {
        if let Expr::Var(name) = expr.fallthrough_operand()
            && let Some(reg) = self.local(name)
        {
            return Ok(reg);
        }
        let reg = *next;
        self.expr(expr, reg)?;
        *next += 1;
        Ok(reg)
    }"""
    scalar_truth = """    fn literal_truth(expr: &Expr) -> Option<bool> {
        match expr {
            Expr::Nil => Some(false),
            Expr::Bool(b) => Some(*b),
            Expr::Int(_) | Expr::Float(_) | Expr::Bytes(_) => Some(true),
            Expr::Paren(inner) => Self::literal_truth(inner),
            Expr::Unary("not", inner) => Some(!Self::literal_truth(inner)?),
            _ => None,
        }
    }"""
    scalar_not = """    fn logical_not(&mut self, expr: &Expr, dest: usize) -> Result<()> {
        if let Some(b) = Self::literal_truth(expr) {
            return self.emit(if b { Op::Loadfalse } else { Op::Loadtrue }, dest, 0, 0);
        }
        match expr.unparen() {
            Expr::Binary(op @ ("and" | "or"), left, right, None) => {
                self.logical_not(left, dest)?;
                self.emit_k(Op::Test, dest, 0, 0, *op == "and")?;
                let skip = self.reserve_jump()?;
                self.logical_not(right, dest)?;
                self.patch(skip)
            }
            Expr::Unary("not", inner)
                if matches!(
                    inner.unparen(),
                    Expr::Binary("==" | "~=" | "<" | "<=" | ">" | ">=", ..)
                ) =>
            {
                self.expr(inner, dest)
            }
            _ => {
                let mut next = dest;
                let source = self.operand(expr, &mut next)?;
                self.emit(Op::Not, dest, source, 0)
            }
        }
    }"""
    scalar_literals = """        self.register(dest)?;
        if matches!(expr, Expr::Unary(..) | Expr::Binary(..) | Expr::Chain(..))
            && let Some(n) = Self::folded_number(expr)
        {
            return self.load(dest, n);
        }
        match expr {
            Expr::Nil => self.emit(Op::Loadnil, dest, 0, 0),
            Expr::Bool(b) => self.emit(if *b { Op::Loadtrue } else { Op::Loadfalse }, dest, 0, 0),"""
    abc_constructor = """    pub(crate) fn abc_op(op: Opcode, a: u8, b: u8, c: u8, k: bool) -> Self {
        Self(abc_bits(op as u8, a, b, c, k))
    }"""
    compiler = (ROOT / "src/compiler.rs").read_text(encoding="utf8")
    numeric_fold_gate = """    pub(crate) fn numeric_constant(&self) -> Option<crate::Value> {
        use crate::Value::{Float, Int};
        let result = match self {
            Self::Int(i) => return Some(Int(*i)),
            Self::Float(n) => return Some(Float(*n)),
            Self::Paren(inner) => return inner.numeric_constant(),
            Self::Unary(op @ ("-" | "~"), value) => {
                crate::ops::unary(op, value.numeric_constant()?).ok()?
            }
            Self::Binary(op, left, right, _) => {
                return Self::fold_step(op, left.numeric_constant()?, right);
            }
            Self::Chain(first, steps) => {
                let mut value = first.numeric_constant()?;
                for (op, right) in steps {
                    value = Self::fold_step(op, value, right)?;
                }
                return Some(value);
            }
            _ => return None,
        };
        Self::fold_result(result)
    }"""
    float_fold_boundary = """    fn fold_result(result: crate::Value) -> Option<crate::Value> {
        use crate::Value::{Float, Int};
        match result {
            Int(_) => Some(result),
            Float(n) if n != 0.0 && !n.is_nan() => Some(result),
            _ => None,
        }
    }"""
    if (compiler.count(float_fold_boundary) != 1
            or compiler.count('if matches!(op, "/" | "//" | "%") && matches!(rhs, Int(0) | Float(0.0)) {\n'
                              '            return None;\n        }') != 1):
        raise ValueError("review floating zero and NaN folding before comparison lowering")
    if (compiler.count(numeric_fold_gate) != 1 or codegen.count(scalar_emit) != 1
            or codegen.count(scalar_operand) != 1
            or codegen.count(scalar_truth) != 1
            or codegen.count(scalar_not) != 1
            or codegen.count(scalar_literals) != 1
            or opcode.count(abc_constructor) != 1
            or codegen.count('Expr::Unary("not", value) => self.logical_not(value, dest),') != 1):
        raise ValueError("review source literal and resolved-local NOT lowering")
    integer_load = """    fn load(&mut self, dest: usize, value: Constant) -> Result<()> {
        // Lua's signed Bx operand is biased by 65535. Avoid inserting
        // small numeric literals into the function's constant table.
        let immediate = match &value {
            Constant::Int(n) if (-65_535..=65_536).contains(n) => {
                Some((crate::opcode::Opcode::Loadi, *n))
            }
            Constant::Float(n)
                if (-65_535.0..=65_536.0).contains(n)
                    && n.fract() == 0.0
                    && n.to_bits() != (-0.0f64).to_bits() =>
            {
                Some((crate::opcode::Opcode::Loadf, *n as i64))
            }
            _ => None,
        };
        if let Some((name, n)) = immediate {
            self.proto.code.push(bx(name, dest, (n + 65_535) as usize)?);
            return Ok(());
        }
        let index = self.constant(value);
        self.load_index(dest, index)
    }

    fn load_index(&mut self, dest: usize, index: usize) -> Result<()> {
        let (load, extra) = constant_words(dest, index).ok_or(if dest >= 255 {
            "bytecode operand overflow"
        } else {
            "too many constants"
        })?;
        self.proto.code.push(load.0);
        if let Some(extra) = extra {
            self.proto.code.push(extra.0);
        }
        Ok(())
    }"""
    integer_bx = """fn bx(op: crate::opcode::Opcode, dest: usize, index: usize) -> Result<u32> {
    if index > 131_071 {
        return Err("bytecode index out of range".into());
    }
    lowering::bx_word(op as u32, byte(dest)?, index)
        .ok_or_else(|| "bytecode index out of range".into())"""
    integer_constant_math = """    fn constant_math(
        &mut self,
        op: &str,
        event: usize,
        left: &Expr,
        right: &Expr,
        dest: usize,
    ) -> Result<bool> {
        let (operand, value, flip) = if let Some(n) = Self::folded_number(right) {
            (left, n, false)
        } else if matches!(op, "+" | "*" | "&" | "|" | "~" | "<<")
            && let Some(n) = Self::folded_number(left)
        {
            (right, n, true)
        } else {
            return Ok(false);
        };
        if let Constant::Int(i) = value
            && let Some(encoded) = lowering::immediate(event, flip, i)
        {
            let mut next = dest;
            let reg = self.operand(operand, &mut next)?;
            lowering::emit_immediate(&mut self.proto.code, encoded, byte(dest)?, byte(reg)?);
            return Ok(true);
        }
        let Some(event) = lowering::indexed_event(event, flip, matches!(value, Constant::Int(_)))
        else {
            return Ok(false);
        };
        let index = self.constant(value);
        if !short_constant(index) {
            return Ok(false);
        }
        let mut next = dest;
        let reg = self.operand(operand, &mut next)?;
        let (word, helper) =
            lowering::indexed_pair(event, flip, byte(dest)?, byte(reg)?, byte(index)?);
        self.proto.code.push(word);
        self.proto.code.push(helper);
        Ok(true)
    }"""
    integer_local_math = """    fn local_math(&mut self, expr: &Expr, dest: usize) -> Result<bool> {
        let Expr::Binary(op, left, right, None) = expr else {
            return Ok(false);
        };
        let Some(event) = Self::arithmetic(op) else {
            return Ok(false);
        };
        let local = |value: &Expr| match value.unparen() {
            Expr::Var(name) => self.local(name),
            _ => None,
        };
        match (local(left), local(right)) {
            (Some(lhs), Some(rhs)) => {
                self.register_math(event, dest, lhs, rhs)?;
                Ok(true)
            }
            // constant_math emits only when the other operand folds to
            // a number. The remaining input is already a local, so no
            // temporary can overwrite the destination before MMBIN*.
            (Some(_), None) | (None, Some(_)) => self.constant_math(op, event, left, right, dest),
            (None, None) => Ok(false),
        }
    }"""
    integer_binary_choice = """            Expr::Binary(op, left, right, span) => {
                if span.is_none() && self.comparison(op, left, right, true, dest)? {
                    self.proto.code.extend(lowering::boolean_words(byte(dest)?));
                    return Ok(());
                }
                if self.local_math(expr, dest)? {
                    return Ok(());
                }
                if span.is_none()
                    && let Some(event) = Self::arithmetic(op)
                {
                    if self.constant_math(op, event, left, right, dest)? {
                        return Ok(());
                    }
                    let mut next = dest;
                    let lhs = self.operand(left, &mut next)?;
                    let rhs = self.operand(right, &mut next)?;
                    return self.register_math(event, dest, lhs, rhs);
                }"""
    if (codegen.count(integer_load) != 1
            or codegen.count(integer_bx) != 1
            or codegen.count(integer_constant_math) != 1
            or codegen.count(integer_local_math) != 1
            or codegen.count(integer_binary_choice) != 1):
        raise ValueError("review integer literal pool selection and local immediate arithmetic lowering")
    condition_lowering = """    fn comparison(
        &mut self,
        op: &str,
        left: &Expr,
        right: &Expr,
        jump_on_true: bool,
        scratch: usize,
    ) -> Result<bool> {
        if !matches!(op, "==" | "~=" | "<" | ">" | "<=" | ">=") {
            return Ok(false);
        }
        let (name, literal, swap) = match (left, right) {
            (Expr::Var(x), lit) if self.local(x).is_some() => (x, lit, false),
            (lit, Expr::Var(y)) if self.local(y).is_some() => (y, lit, true),
            (Expr::Var(x), lit) => (x, lit, false),
            (lit, Expr::Var(y)) => (y, lit, true),
            _ => return Ok(false),
        };
        let local = self.local(name);
        let op = lowering::comparison_order(op, swap);
        let constant = match literal {
            Expr::Bytes(s) => Constant::Bytes(s.clone()),
            Expr::Nil => Constant::Nil,
            Expr::Bool(b) => Constant::Bool(*b),
            _ => match Self::folded_number(literal) {
                Some(k) => k,
                None => return Ok(false),
            },
        };
        let immediate = match constant {
            Constant::Int(i) if (-127..=128).contains(&i) => Some((i, false)),
            Constant::Float(n) if (-127.0..=128.0).contains(&n) && n.fract() == 0.0 => {
                Some((n as i64, true))
            }
            _ => None,
        };
        let captured = if local.is_none() {
            let Some(index) = self.upvalue(name) else {
                return Ok(false);
            };
            Some(index)
        } else {
            None
        };
        let a = local.unwrap_or(scratch);
        let word = if let Some((n, float)) = immediate {
            lowering::compare_small(op, byte(a)?, n, float, jump_on_true)
                .ok_or("invalid immediate comparison")?
        } else if matches!(op, "==" | "~=")
            && let index = self.constant(constant)
            && short_constant(index)
        {
            lowering::compare_pool(op, byte(a)?, byte(index)?, jump_on_true)
                .ok_or("invalid constant comparison")?
        } else if local.is_some() {
            self.expr(literal, scratch)?;
            lowering::relation(op, byte(a)?, byte(scratch)?, jump_on_true)
                .ok_or("unknown comparison operator")?
        } else {
            return Ok(false);
        };
        if let Some(index) = captured {
            self.register(scratch)?;
            self.emit(Op::Getupval, scratch, index, 0)?;
        }
        self.proto.code.push(word);
        Ok(true)
    }

    fn condition(&mut self, expr: &Expr) -> Result<usize> {
        if let Expr::Binary(op, lhs, rhs, None) = expr
            && self.comparison(op, lhs, rhs, false, self.top)?
        {
            return self.reserve_jump();
        }
        let mut next = self.top;
        let reg = self.operand(expr, &mut next)?;
        self.emit(Op::Test, reg, 0, 0)?;
        self.reserve_jump()
    }"""
    condition_if = """    fn conditional(&mut self, branches: &[(Expr, Block)], fallback: &Block) -> Result<()> {
        let mut ends = Vec::new();
        for (index, (condition, body)) in branches.iter().enumerate() {
            let skip = self.condition(condition)?;
            self.scope(body)?;
            if index + 1 < branches.len() || !fallback.is_empty() {
                ends.push(self.reserve_jump()?);
            }
            self.patch(skip)?;
        }
        self.scope(fallback)?;
        for end in ends {
            self.patch(end)?;
        }
        Ok(())
    }"""
    condition_patch = """    fn reserve_jump(&mut self) -> Result<usize> {
        let pc = self.proto.code.len();
        self.emit(Op::Jmp, 0, 0, 0)?;
        Ok(pc)
    }

    fn patch(&mut self, pc: usize) -> Result<()> {
        self.proto.code[pc] = jump(pc, self.proto.code.len())?;
        Ok(())
    }"""
    condition_jump = """fn jump(from: usize, to: usize) -> Result<u32> {
    lowering::jump_word(from, to).ok_or_else(|| "jump out of range".into())
}"""
    comparison_upvalue = """                Opcode::Getupval => {
                    let value = self.live_upvalue(r, b)?.borrow().clone();
                    r.write(a, value)?;
                }"""
    if (codegen.count(condition_lowering) != 1 or source.count(comparison_upvalue) != 1
            or codegen.count(condition_if) != 1
            or codegen.count(condition_patch) != 1
            or codegen.count(condition_jump) != 1
            or codegen.count("fn short_constant(index: usize) -> bool {\n    u8::try_from(index).is_ok()") != 1):
        raise ValueError("review source comparison selection and patched conditional jump")
    logical_values = """                if matches!(*op, "and" | "or") {
                    if lhs == dest {
                        self.emit_k(Op::Test, dest, 0, 0, *op == "or")?;
                    } else {
                        self.emit_k(Op::Testset, dest, lhs, 0, *op == "or")?;
                    }
                    let skip = self.reserve_jump()?;
                    self.expr(right, dest)?;
                    return self.patch(skip);
                }"""
    logical_local_returns = """    fn return_statement(&mut self, exprs: &[Expr]) -> Result<()> {
        if let [expr] = exprs
            && let Expr::Var(name) = expr.unparen()
            && let Some(reg) = self.local(name)
        {
            return self.return_values(reg, 2);
        }"""
    logical_return_emit = """    fn return_values(&mut self, base: usize, count: usize) -> Result<()> {
        self.emit_k(Op::Return, base, count, self.return_adjustment(), true)
    }"""
    logical_result_list = """    fn list(&mut self, exprs: &[Expr], base: usize) -> Result<usize> {
        for (i, expr) in exprs.iter().enumerate() {
            if i + 1 == exprs.len() && self.multiple(expr, base + i, 0)? {
                return Ok(0);
            }
            self.expr(expr, base + i)?;
        }
        Ok(exprs.len() + 1)
    }"""
    logical_short_return = """    let short = match (word >> 16) & 255 {
        1 => Opcode::Return0,
        2 => Opcode::Return1,
        _ => return Some(long),
    };
    Some((word & 0x00ff_7f80) | short as u32)
}"""
    ops = (ROOT / "src/ops.rs").read_text(encoding="utf8")
    truth_body = """pub fn truth(v: &Value) -> bool {
    !matches!(v, Nil | Bool(false))
}"""
    fixed_return = "Opcode::Return1 => return Ok(Step::End(ByteExit::Return(vec![r.read(a)?]))),"
    local_copy = "Place::Local(reg) => self.emit(Op::Move, dest, reg, 0),"
    if (any(codegen.count(part) != 1 for part in (
                logical_values, logical_local_returns, logical_return_emit,
                logical_result_list, logical_short_return, local_copy))
            or ops.count(truth_body) != 1 or source.count(fixed_return) != 1):
        raise ValueError("review logical source selection and single-result return")
    comparison_value = """    fn binary(&mut self, op: &str, reg: usize, lhs: usize, rhs: usize) -> Result<()> {
        if op == ".." {
            return self.emit(Op::Concat, reg, 2, 0);
        }
        let Some(event) = Self::arithmetic(op) else {
            let word = lowering::relation(op, byte(lhs)?, byte(rhs)?, true)
                .ok_or("unknown binary operator")?;
            self.proto.code.push(word);
            self.proto.code.extend(lowering::boolean_words(byte(reg)?));
            return Ok(());
        };
        self.register_math(event, reg, lhs, rhs)
    }"""
    comparison_left = """                let mut next = dest;
                let lhs = if *op == ".." {
                    self.expr(left, dest)?;
                    next += 1;
                    dest
                } else {
                    self.operand(left, &mut next)?
                };"""
    comparison_right = """                self.expr(right, next)?;
                if let Some((line, _)) = span {
                    self.flush_lines();
                    self.line = *line;
                }
                self.binary(op, dest, lhs, next)?;"""
    if (any(codegen.count(part) != 1 for part in (
                comparison_value, comparison_left, comparison_right))
            or ops.count('("not", v) => Ok(Bool(!truth(&v)))') != 1):
        raise ValueError("review comparison value materialization and NOT evaluation")
    print("register wire tags, operand methods and selected dispatch arms match")


def check_userdata_gc():
    model = (ROOT / "verification/userdata_gc.rs").read_text(encoding="utf8")
    for name, path in (
        ("userdata_create", "c-host/client.c"),
        ("userdata_publish", "c-host/client.c"),
        ("allocation_retry", "c-host/child_alloc.inc"),
        ("worker_userdata", "src/host_api.rs"),
        ("allocation_checkpoint", "src/host_control.rs"),
        ("reservation_protocol", "src/host_control.rs"),
        ("finalize_refusal", "src/gc.rs"),
        ("deferred_root", "src/gc.rs"),
        ("userdata_retire", "src/gc.rs"),
        ("userdata_delivery", "src/host_api.rs"),
        ("userdata_unlink", "c-host/alloc.inc"),
        ("userdata_rejection", "c-host/client.c"),
        ("userdata_dispose_reply", "c-host/client.c"),
        ("worker_table", "src/host_api.rs"),
        ("thread_preallocation", "src/host_api.rs"),
        ("load_preallocation", "src/host_api.rs"),
        ("worker_thread_publish", "src/coroutine.rs"),
        ("client_thread_allocate", "c-host/threads.inc"),
        ("client_thread_wrapper", "c-host/child_alloc.inc"),
        ("client_load_enter", "c-host/client.c"),
        ("client_load_finish", "c-host/client.c"),
        ("client_table", "c-host/client.c"),
        ("table_identity_decode", "c-host/reply_frame.h"),
        ("client_string_push", "c-host/client.c"),
        ("client_string_export", "c-host/client.c"),
        ("worker_string_push", "src/host_api.rs"),
        ("restore_number", "src/host_api.rs"),
        ("emergency_checkpoint", "src/gc.rs"),
        ("external_worker_checkpoint", "src/host_api.rs"),
        ("external_client_publish", "c-host/alloc.inc"),
        ("external_client_dispose", "c-host/alloc.inc"),
        ("numeric_conversion_state", "c-host/client.c"),
        ("numeric_conversion_reply", "c-host/client.c"),
        ("numeric_conversion_result", "c-host/client.c"),
        ("numeric_conversion_client", "c-host/client.c"),
        ("numeric_stack_address", "src/test_stack.rs"),
        ("numeric_stack_resolve", "src/test_stack.rs"),
        ("numeric_stack_put", "src/test_stack.rs"),
        ("numeric_conversion_frame", "c-host/reply_frame.h"),
        ("numeric_conversion_tag", "src/host_reply.rs"),
        ("worker_closure_checkpoint", "src/host_api.rs"),
        ("client_closure_checkpoint", "c-host/client.c"),
        ("worker_concat_debit", "src/host_api.rs"),
        ("worker_concat_checkpoint", "src/host_api.rs"),
        ("client_format_checkpoint", "c-host/auxiliary.inc"),
        ("client_format_export", "c-host/auxiliary.inc"),
        ("collector_restart", "src/gc.rs"),
        ("string_layout", "src/gc.rs"),
        ("published_string_identity", "src/host_copies.rs"),
        ("finalizer_reply", "c-host/client.c"),
        ("allocation_reservation_reply", "c-host/client.c"),
        ("allocation_release_boundary", "src/host_api.rs"),
    ):
        source = (ROOT / path).read_text(encoding="utf8")
        marker = rf"^// BEGIN {name}\n(.*?)^// END {name}$"
        blocks = re.findall(marker, model, re.M | re.S)
        if len(blocks) != 1:
            raise ValueError(f"expected one automatic GC excerpt for {name}")
        excerpt = "\n".join(
            line.removeprefix("// ") if line != "//" else "" for line in blocks[0].splitlines()
        )
        if not any(source.count(indent(excerpt, " " * width)) == 1
                   for width in (0, 4, 8, 12, 16, 20)):
            raise ValueError(f"review automatic allocation GC protocol in {name}")
    api = (ROOT / "src/host_api.rs").read_text(encoding="utf8")
    if api.count("self.host_allocation_step(s)?;") != 7:
        raise ValueError("review coverage of automatic GC shared caller entry points")
    print("automatic allocation and userdata GC excerpts match")


if __name__ == "__main__":
    check_calendar()
    check_loaded_name()
    check_decimal_roundtrip()
    check_hex_format()
    check_math_order()
    check_handler_frames()
    check_load_reader_boundary()
    check_userdata_gc()
    check_register_fragment()
    for entry in KERNELS:
        check(*entry)
