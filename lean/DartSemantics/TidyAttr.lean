module
public import Lean.Meta.Tactic.Simp
public meta import Lean.Meta.Tactic.Simp.Attr

/-!
# The simp set `dart_wp_tidy`

The proof-mode tactic `dart_wp_tidy` (in `ProofMode.lean`) tidies the goal after a step with a fixed
set of rewrite rules. Giving `simp only` the rules as a long list makes it build an index of them
(a discrimination tree) from scratch on every call, which is most of the cost of a call. Instead,
the rules are tagged with the *simp attribute* `dart_wp_tidy`, declared here: `simp` keeps an index
of the lemmas with the attribute, built as they're tagged, and `simp only [dart_wp_tidy]` uses it.

The attribute is declared in a module of its own because a simp attribute can't be used in the
module that declares it: `register_simp_attr` registers it when the module is *imported* (with
Lean's `initialize`), so it only exists in modules that import this one. It's `meta` code, which
runs at compile time.
-/

public meta section

/-- The rewrite rules that the proof-mode tactic `dart_wp_tidy` uses (see `ProofMode.lean`). -/
register_simp_attr dart_wp_tidy
