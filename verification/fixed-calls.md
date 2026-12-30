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

## Two returned values

The `pair` theorem uses the same machinery for a callee returning two
parameters. Each result independently selects either parameter. The
caller assigns the pair to two locals and returns both locals. The
proof covers all projected values, including nil, identical inputs,
opaque identities and closures. When both destinations name the same
local, the right-hand store precedes the left-hand store. The first
result wins and the other local is unchanged.

`two_result_calls_match_proof_words` compares all four callee projections
and four caller destination combinations against the compiler.
`aliased_result_assignments_match_lua_5_5_1` checks the 16 combinations
through the actual bytecode interpreter with two distinguishable
integers and reference outputs from Lua 5.5.1.

## Arbitrary straight-line callees

[The sequence proof](fragments/sequence.rs) extends the arithmetic
example to a finite sequence of resolved local assignments. The CALL
and return counts vary independently. Parameters come from the old
caller, any unused callee slots are initialized to nil, and every
assignment reads the previous assignment's state. A separate source
evaluator defines the result. Its success requires valid register
indices and integer operations, including nonzero divisors.

The theorem constructs the CALL, arithmetic pairs and specialized
RETURN0, RETURN1 or general fixed RETURN. It executes the emitted words
and proves every final caller slot agrees with the evaluator, including
discarded, padded and overlapping results. The returned range is already
contiguous. Lowering a list of arbitrary expressions into that range
is a separate obligation. The general fixed RETURN assumes no pending
closers.

## Return specialization

The source checker links five production kernels to the sequence proof.
`has_closer` detects exactly the occurrence of TBC or TFORPREP anywhere
in the emitted words. The proof establishes the absence of both in these
arithmetic bodies, scans the complete emitted code, and runs the
production `specialize_return` on both the explicit and implicit returns.
The rewrite rejects invalid opcodes and leaves unrelated instructions
unchanged. For RETURN and TAILCALL it clears K and preserves A, B and C.
Only a RETURN with no hidden-argument adjustment and B equal to one or
two changes its opcode to RETURN0 or RETURN1. The proof compares every
fixed result before and after rewriting, including nil padding. It covers
the full specialization loop and the eligibility checks. Unsupported
flag values, TBC, TFORPREP, or a direct child with any in-stack upvalue
prevent every rewrite. The model projects
child prototypes onto their upvalue lists and upvalues onto their
in-stack bit. It assumes that lexical analysis populated these fields
correctly. The encoder regression checks
every A/B pair and all 128 opcode fields.

## Lexical capture and return eligibility

[The parent resolution proof](fragments/upvalues.rs) links three
compiler kernels to the emitted descriptors. The newest local shadows
all prior captures, including an outer environment. Otherwise the first
existing capture wins. A missing name is appended only when it is
`_ENV` or belongs to the outer set. The proof uses the standard Verus
hash set invariant for the parent set and a borrowed string lookup.

`descriptors` builds the child's slots in first-use order and proves
that later captures preserve all earlier selections. `child_closes`
passes those slots to the production return guard and proves the
child inhibits short returns precisely when some name resolves to
a parent local. The successful batch theorem assumes resolvable names,
representable local indices, at most 255 child slots and at most 256
slots counting the parent's initial captures and all requests together.
The individual encoder rejects every index over 255.

The child name list and parent environment are inputs. Parsing,
discovering free names, constructing the parent set, and checking the
whole compiler traversal remain outside the theorem. The regression
`child_descriptors_use_first_capture_and_newest_local` exercises shadowing,
transitive captures, a repeated reference and the environment through
compilation, serialization and execution.

## Runtime cell selection

`materialize` composes the descriptor builder with the VM's
`bind_slots`. If the register window contains all parent locals and
the inherited slot list covers the completed capture list, binding
succeeds. Every entry names the cell selected by lexical lookup.
`shared` proves equal names share a cell even when references are
repeated. The stand-alone kernel also rejects out-of-range slots and
reports the first invalid source in descriptor order.

The projection treats a slot as an allocation identity and relies on
`Rc::clone` preserving that identity. The Rust test
`closure_slots_preserve_identity_and_report_the_first_bad_source`
checks pointer identity, mutation through aliases and both error
classes. Allocation, reference counts and lifetimes are outside this
proof.

## Captured writes and reads

`install_and_call` emits the CLOSURE word, decodes the destination and
prototype and installs the function **after** binding the captured cells.
[The closure body](fragments/exchange.rs) executes SETUPVAL from the
parameter register, GETUPVAL into a fresh temporary and RETURN1. The
updated heap agrees at every cell with installation followed by one
assignment. A read through the written slot observes the argument.
A read through the closure's destination otherwise observes the new
function, including the self-reference of a local recursive definition.
All other reads observe the old value. Both temporary registers are
removed on return.

`captured_write_and_read_match_proof_words` checks the three cases
against the actual compiler and bytecode interpreter. The theorem
takes a resolved one-argument child, an allocated function identity
and a cell map. It excludes function allocation, table insertion,
debug hooks and GC.

## Dispatch from source names

`from_names` begins with the two free names in a child such as
`function(v) x=v; return y end`. It uses the real capture search twice.
Equal names select index zero twice. Distinct names select zero and
one in order. Neither descriptor indices nor a return value are inputs.

The caller uses a separate temporary window above the parent locals.
`dispatch` copies the installed function into that window, decodes
CALL, checks the function identity and prototype, loads the argument
and delivers the result through the register machine's `return_to`.
The theorem includes the same-cell case even for differently named
aliases. The compiler regression also checks the MOVE, LOADI and CALL
sequence that prepares this window. The theorem assumes environment
membership, available names, a representable frame and a single
resolved child. It excludes dynamic callable metamethods, varargs,
yield and dispatch to other functions.

## Constructing the child environment

[The environment proof](fragments/environment.rs) checks the three
production helper bodies that build the child's visible names. The
result is the union of the parent's outer names, prior captures and
locals, with `_ENV` omitted because it is always resolvable. The proof
uses the Verus hash set and iterator contracts, including borrowed
string equality, duplicate insertions and iteration independent of
hash bucket order. It assumes a valid initial parent set.

`from_names` constructs this set internally. A name available to
the parent's resolver is visible in the child, including a local
shadowing an existing capture. The proof still starts with parent
bindings and two source identifiers. It does not derive those bindings
from a parsed Lua program.
