# Fixed calls with overlapping registers

[The fixed call proof](fragments/fixed.rs) uses the production
[ABC encoder](fragments/abc.rs), the arithmetic pair emitter and the
register machine. Run the source checker and verify both
`verification/register.rs` and `verification/flow.rs`. Both units
include the ABC encoder. The flow unit also uses it for variadic calls.

## Caller and callee

`overwrite` constructs the words for a caller like this one.

```lua
function(f, x, y)
  x = f(x, y)
  return x
end
```

The function token is resolved to an integer arithmetic callee.
It can return a new expression, assign the expression to its first
parameter and return it, or do the same with its second parameter.
The caller independently chooses which argument to overwrite.

The proof executes three moves, CALL, the callee's arithmetic pair
and RETURN1, followed by the caller's move and RETURN1. The value
depends on both original operands, even if one or both frames reuse
an operand register. It covers addition, subtraction, multiplication,
modulo, floor division, three bitwise operations and both shifts.
Divisors must be nonzero. The operands range over signed 64-bit values.

`run` also checks an arbitrary fixed result count. It proves the caller
advances by one instruction, the slot for the first result is reused
when requested, extra result slots receive nil and dead temporaries
are cleared. The statement includes calls discarding all results.

## Evidence boundaries

The regression `fixed_caller_and_aliased_returns_match_proof_words`
compares the compiler's output with the model's encodings for 30
callees and two callers. The theorem begins at resolved registers
and a known callee. It derives the execution path and returned value.
Parsing, lexical lookup across the caller and callee, dynamic function
selection, hooks, metamethods, captured slots, pending closers and GC
are outside this result. It uses the modeled register vector and
selected source-checked kernels.
