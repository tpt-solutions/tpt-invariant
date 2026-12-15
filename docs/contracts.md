# Contract language reference

Contracts are written as attributes and macros on free functions. They have no
runtime effect: the macros only check their syntax, and `cargo invariant check`
verifies them.

```rust
use tpt_invariant::contracts::{ensures, invariant, requires};

#[requires(x > 0)]
#[ensures(result >= x)]
fn next_multiple_of_two(x: u8) -> u8 {
    x + (x % 2)
}
```

## Which functions are checked

`cargo invariant check` verifies a function only when it carries at least one
`#[requires]` or `#[ensures]`. To check a function with no precondition or
postcondition, write `#[requires(true)]`. This is how the examples opt their
functions in.

## `#[requires(..)]`

A precondition. It is assumed on entry. Inputs that violate it are excluded
from the search, so a bug that needs such an input is not reported. Several
`requires` clauses are conjoined. Each one is a Boolean expression over the
parameters, with the same grammar as `ensures` except for `result` and `old`.

## `#[ensures(..)]`

A postcondition. It is asserted at every return point, including early
`return`s. The expression may use:

- the parameters, as they are at the return point;
- `result`, the value being returned (not available in unit-returning functions);
- `old(x)`, the value a parameter had on entry. The argument must be a plain
  variable name. `old` cannot be nested, and it is only valid in `ensures`.

Several `ensures` clauses are conjoined. A failing clause is reported as a
counterexample. Only the first counterexample found is shown.

## `invariant!(..)`

A loop invariant. Write it as a top-level statement of a loop body:

```rust
fn count_up(n: u8) -> u8 {
    let mut i: u8 = 0;
    while i < n {
        invariant!(i <= n);
        i += 1;
    }
    i
}
```

The invariant is asserted on every arrival at the loop header, including the
first. It is also assumed when the inductive step starts (see
[tiers.md](tiers.md)). An invariant nested inside an `if` or another block is
rejected. An `invariant!` outside a loop body is rejected.

Invariants strengthen the inductive step. Without a suitable invariant, `--prove`
usually cannot establish a loop for every input, and the result stays bounded.

## Expressions

Allowed in `requires`, `ensures` and `invariant!`:

- integer and `bool` literals;
- plain variable names (no paths, no fields, no dereference);
- unary `-` and `!`;
- arithmetic `+ - * / %`, bitwise `& | ^ << >>`;
- comparisons `== != < <= > >=`;
- logical `&&` and `||`;
- parentheses.

Not allowed: function calls (other than `old(..)` in `ensures`), method calls,
indexing, field access, casts, assignment operators, and any other macro.

Verification uses Rust's debug semantics. An arithmetic operation whose result
leaves its type is a verification failure (`u8::MAX + 1` is a counterexample),
and so are division by zero and `MIN / -1`. `wrapping_*` and `checked_*` calls
in a body are modelled exactly. (`checked_*` is not lowered yet.)

## Function bodies

Supported: integers up to 64 bits, `bool`, `let` and `let mut`, assignment and
compound assignment, `if`/`else`, `while`, `loop` with `break` and `continue`,
`for` over integer ranges, `match` on integers and `bool`, `return`,
`assert!`, `assert_eq!`, `assert_ne!`, `debug_assert!`, `unreachable!`,
`panic!`, `as` casts between integers and `bool`, the methods `abs`, `min`,
`max`, `wrapping_add`, `wrapping_sub` and `wrapping_mul`, and fixed-size arrays
(see below).

### Arrays

A fixed-size array `[T; N]` of integers or `bool`, with `N` an integer literal
from 1 to 256, may be a `let` binding, a parameter, or a local that is
assigned to. Its elements are checked like any other locals.

- Array literals `[a, b, c]` and repeat expressions `[e; N]` (in `let` and
  assignment).
- Reads `a[i]` and writes `a[i] = v`, and compound writes such as `a[i] += v`.
  Each access asserts `i < N`, which is a verification failure when it does
  not hold. The index is `usize`, as in Rust.
- `a.len()`, which is the constant `N`.
- Whole-array `let` and assignment from another array or a literal, copying the
  elements.

Arrays are not supported as call arguments, return values, or values in
expressions such as `old(a)`, and `for` loops do not iterate over them. A
parameter of array type is split into one parameter per element, named `a[0]`,
`a[1]` and so on, so a counterexample lists each element. Element access is
checked over the whole array, so a long array makes each query larger. This is
why arrays are capped at 256 elements.

### Calls

A call to a free function in the same crate that has a contract is verified
through that contract, which is modular verification. An associated function
of an inherent `impl` block is named by its type, so `Counter::bump(x)` uses
the contract of `bump` in `impl Counter`, and `Self::bump(x)` inside that impl
means the same. Trait impls and generic impls are not in the table, so calls
through them are `unsupported`.

The rules below apply to both kinds of call:

- its `requires` clauses are asserted at the call, with the arguments
  substituted for its parameters;
- its result is an arbitrary value of the return type, and its `ensures`
  clauses are assumed about it. Each call gets its own value.

So the caller can rely on the callee's `ensures`, and nothing more. Two rules
follow from this:

- **A caller's proof assumes its callees.** If a callee is not proven (it is
  bounded, unsupported, or has a counterexample), any caller that is proven
  because of it is reported as `unsupported`, with the callee named. The check
  repeats through chains of callers.
- **Recursion uses the contract too.** A recursive call assumes the function's
  own contract. A proof therefore shows that the postconditions hold and that
  no panic occurs, assuming the calls return. It does not show termination.

Functions outside the same crate, and functions whose names are defined more
than once in the crate, are not in the contract table. A call to one of them
is `unsupported`, and so is a call whose argument count does not match.

Not yet supported, and reported as unsupported: generics, `const fn`, `async
fn`, `unsafe fn`, `extern` functions, `self` methods (a method is checked only
as an associated function, with no receiver), heap data (slices, `Vec`,
structs, enums), arrays longer than 256 elements, and integers wider than 64
bits.

The verdict for an unsupported function is `unsupported`, and it exits with
code 2.
