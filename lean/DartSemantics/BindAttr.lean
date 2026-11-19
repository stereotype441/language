module
public import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# The simp set `dart_bind_simp`

The operations that bind variables to cells (`LoweredExpr.resolve` and its helpers, and
`LoweredExpr.bindVariables`) and that fill in a function body's integer modes and `super` slots
(`LoweredExpr.withIntMode`, `LoweredExpr.withSuperclass`) are computed in proofs by `simp` with
their *equation lemmas*: one lemma per case of the definition, such as
`(var v T).resolve x ℓ = if v = x then varAt v T ℓ else var v T`. Lean generates a definition's
equation lemmas the first time they're needed, which for these large definitions takes a few
seconds each. A proof file that imports the definitions without re-exporting them (a plain `import`
in a module) can't reuse lemmas generated elsewhere: Lean generates private copies of them in that
file. So writing `simp only [LoweredExpr.resolve]` in a tactic costs several seconds in every file
that uses the tactic.

Instead, `Resolve.lean` tags these definitions with the *simp attribute* `dart_bind_simp`, declared
here. Tagging a definition with a simp attribute generates its equation lemmas once, in the tagging
module, and records them in the simp set; `simp only [dart_bind_simp]` then uses the recorded
lemmas, in any file. (It also uses the simp set's index of its lemmas, rather than building one
from a list of lemmas on each call.) The proof-mode tactics `dart_resolve_simp` and
`dart_bind_params` (in `ProofMode.lean`) use it.

The attribute is declared in a module of its own because a simp attribute can't be used in the
module that declares it: `register_simp_attr` registers it when the module is *imported* (with
Lean's `initialize`), so it only exists in modules that import this one. It's `meta` code, which
runs at compile time.
-/

public meta section

/--
The equation lemmas of the operations that bind variables to cells and fill in a function body's
integer modes and `super` slots (see `Resolve.lean`), which the proof-mode tactics
`dart_resolve_simp` and `dart_bind_params` use (see `ProofMode.lean`).
-/
register_simp_attr dart_bind_simp
