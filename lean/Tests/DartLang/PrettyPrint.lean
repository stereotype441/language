module
import DartSemantics
import DartLang.SimpleTypes

/-!
# Tests of printing constructors in leading-dot form

`DartLang.PrettyPrint` makes Lean display the constructors of the semantics' types in leading-dot
form (`.val (.int 0)` rather than `LoweredExpr.val (Value.int 0)`), unless the option
`dart.pp.dotCtors` is off. These tests pin down the printed form of some terms, with the option on
and off, and of a goal in proof mode.

Each test is a `#guard_msgs in` command: it checks that the messages that the command after it
produces (here, the output of `#check` or `trace_state`) are exactly the ones in its doc comment.
`(whitespace := lax)` makes the comparison treat any run of whitespace as a single space, so that
long expected messages can be broken over several lines.

The local notations below make `LoweredExpr`, `Value` and `Cell` tokens, as in the other files, so
Lean quotes them with `«…»` wherever it prints them as names.
-/

namespace DartSemantics.Tests.PrettyPrint

open DartLang SimpleType Iris Iris.BI Iris.ProgramLogic

local notation "LoweredExpr" => LoweredExpr (τ := SimpleType)
local notation "Value" => Value (τ := SimpleType)
local notation "Cell" => Cell (τ := SimpleType)

/-!
A nested `LoweredExpr`, with a list of statements and a constructor without arguments
(`Value.null`). The outermost `LoweredExpr.seq` is displayed with Lean's field notation
(`m₁.seq m₂`), as before; its arguments are in leading-dot form.
-/

/-- info: (.val (.int 0)).seq (.block [.labeled "L" (.val .null), .brk "L"]) : «LoweredExpr» -/
#guard_msgs in
#check (LoweredExpr.seq (.val (.int 0)) (.block [.labeled "L" (.val .null), .brk "L"]) :
  LoweredExpr)

/-! The same term, with the option off: constructors are displayed with their full names. -/

/--
info: («LoweredExpr».val («Value».int 0)).seq
  («LoweredExpr».block
    [«LoweredExpr».labeled "L" («LoweredExpr».val «Value».null), «LoweredExpr».brk "L"]) :
  «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
set_option dart.pp.dotCtors false in
#check (LoweredExpr.seq (.val (.int 0)) (.block [.labeled "L" (.val .null), .brk "L"]) :
  LoweredExpr)

/-! `Cell`'s constructors, which `DartSemantics.State` registers. -/

/--
info: fun ℓ => (.object "C" int [("C::f", ℓ)], .val (.int 0), .uninit) :
  (ℓ : Loc) → «Cell» × «Cell» × «Cell»
-/
#guard_msgs (whitespace := lax) in
#check fun ℓ : Loc => (Cell.object "C" int [("C::f", ℓ)], Cell.val (.int 0), (Cell.uninit : Cell))

/-!
A partial application of a constructor keeps its full name, and a full one is in leading-dot form
(here with field notation off, so that the full application isn't displayed as
`m.seq (.val .null)`).
-/

/--
info: fun m => («LoweredExpr».seq m, .seq m (.val .null)) :
  «LoweredExpr» → («LoweredExpr» → «LoweredExpr») × «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
set_option pp.fieldNotation false in
#check fun m : LoweredExpr => (LoweredExpr.seq m, LoweredExpr.seq m (.val .null))

/-!
Functions whose `LoweredExpr` argument isn't their first explicit one, displayed in field notation
by `pp_receiver_notation` (`m.withIntMode .checked` for `LoweredExpr.withIntMode .checked m`), and
with generalized field notation off.
-/

/--
info: fun x ℓ m => (m.withIntMode .checked, (m.seq (.val .null)).bindVariables [(x, ℓ)]) :
  Variable → Loc → «LoweredExpr» → «LoweredExpr» × «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
#check fun (x : Variable (τ := SimpleType)) (ℓ : Loc) (m : LoweredExpr) =>
  (LoweredExpr.withIntMode .checked m, LoweredExpr.bindVariables [(x, ℓ)] (.seq m (.val .null)))

/--
info: fun x ℓ m =>
  («LoweredExpr».withIntMode .checked m,
    «LoweredExpr».bindVariables [(x, ℓ)] (.seq m (.val .null))) :
  Variable → Loc → «LoweredExpr» → «LoweredExpr» × «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
set_option pp.fieldNotation.generalized false in
#check fun (x : Variable (τ := SimpleType)) (ℓ : Loc) (m : LoweredExpr) =>
  (LoweredExpr.withIntMode .checked m, LoweredExpr.bindVariables [(x, ℓ)] (.seq m (.val .null)))

/-! A partial application keeps its full name. -/

/-- info: «LoweredExpr».withIntMode .checked : «LoweredExpr» → «LoweredExpr» -/
#guard_msgs (whitespace := lax) in
#check (LoweredExpr.withIntMode (τ := SimpleType) .checked)

/-!
A receiver in leading-dot form is parenthesized in field notation, both Lean's own (for
`Cell.isVar`, whose `Cell` argument is its first explicit one) and `pp_receiver_notation`'s: Lean
would read `.uninit.isVar` as the single name `.uninit.isVar`.
-/

/-- info: ((.uninit).isVar, (.null).withIntMode .checked) : Bool × «LoweredExpr» -/
#guard_msgs (whitespace := lax) in
#check ((Cell.uninit : Cell).isVar, LoweredExpr.withIntMode (τ := SimpleType) .checked .null)

/-!
Large terms are displayed in time linear in their size: these checks fail if displaying them takes
more than a small budget of `maxHeartbeats` (Lean's limit on the work a command may take; the
default is 200000). A delaborator that delaborated the arguments of an application and then failed
would make Lean delaborate them again, at every level, taking time exponential in the depth: then
these terms would be displayed as `[⋯, ⋯]` or `⋯.ret`, once the budget ran out.
-/

/--
info: [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true] : _root_.List Bool
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 10000 in
#check [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
  true]

/--
info: [.null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null,
  .null, .null, .null] : _root_.List «Value»
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 10000 in
#check ([.null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null,
  .null, .null, .null, .null] : List Value)

/--
info: (.int 0).ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret.ret : «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 10000 in
#check (LoweredExpr.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret (.ret
  (.ret (.ret (.ret (.int 0)))))))))))))))) : LoweredExpr)

/--
info: (.int 0).seq ((.int 1).seq ((.int 2).seq ((.int 3).seq ((.int 4).seq ((.int 5).seq ((.int
  6).seq ((.int 7).seq ((.int 8).seq ((.int 9).seq ((.int 10).seq ((.int 11).seq ((.int 12).seq
  ((.int 13).seq ((.int 14).seq (.int 15))))))))))))))) : «LoweredExpr»
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 10000 in
#check (LoweredExpr.seq (.int 0) (.seq (.int 1) (.seq (.int 2) (.seq (.int 3) (.seq (.int 4) (.seq
  (.int 5) (.seq (.int 6) (.seq (.int 7) (.seq (.int 8) (.seq (.int 9) (.seq (.int 10) (.seq (.int
  11) (.seq (.int 12) (.seq (.int 13) (.seq (.int 14) (.int 15))))))))))))))) : LoweredExpr)

/-!
Constructors and functions displayed in Lean's field notation with a receiver in leading-dot form,
applied to arguments or not.
-/

/--
info: ((.null).seq (.int 1), (.null).ret, (.null).primEq? .null) : «LoweredExpr» × «LoweredExpr» ×
  Option Bool
-/
#guard_msgs (whitespace := lax) in
#check (LoweredExpr.seq (τ := SimpleType) .null (.int 1), LoweredExpr.ret (τ := SimpleType) .null,
  Value.primEq? (τ := SimpleType) .null .null)

variable {hlc : HasLC} {GF : BundledGFunctors} [DartGS SimpleType hlc GF]
variable [P : SemanticParams SimpleType]

include hlc

/-!
A goal in proof mode, as the InfoView shows it (`trace_state` prints the goal as a message): the
points-to's cell, the expression and the postcondition are in leading-dot form.
-/

/--
trace: hlc : HasLC
GF : BundledGFunctors
inst✝ : DartGS SimpleType hlc GF
P : SemanticParams SimpleType
ℓ : Loc
⊢
  ∗H : ℓ ↦ .val (.int 0)
  ⊢ WP ((.val .null).seq (.val (.int 1))) {{ o, ⌜o = .normal (.int 1)⌝ }}
-/
#guard_msgs (whitespace := lax) in
example (ℓ : Loc) : ℓ ↦ (.val (.int 0) : Cell) ⊢@{IProp GF}
    WP (LoweredExpr.seq (τ := SimpleType) (.val .null) (.val (.int 1))) {{ o,
      ⌜o = DartLang.Outcome.normal (τ := SimpleType) (.int 1)⌝ }} := by
  iintro H
  trace_state
  wp_pures
  ipureintro
  trivial

/-! A goal with a function displayed by `pp_receiver_notation`. -/

/--
trace: hlc : HasLC
GF : BundledGFunctors
inst✝ : DartGS SimpleType hlc GF
P : SemanticParams SimpleType
⊢
  ⊢ WP ((.null).withIntMode .checked) {{ o, ⌜o = .normal .null⌝ }}
-/
#guard_msgs (whitespace := lax) in
example : ⊢@{IProp GF} WP (LoweredExpr.withIntMode (τ := SimpleType) .checked .null) {{ o,
    ⌜o = DartLang.Outcome.normal (τ := SimpleType) .null⌝ }} := by
  iintro
  trace_state
  simp only [LoweredExpr.withIntMode]
  wp_pures
  ipureintro
  trivial

end DartSemantics.Tests.PrettyPrint
