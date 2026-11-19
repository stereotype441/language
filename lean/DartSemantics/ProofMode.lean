module
public import DartSemantics.PrimitiveLaws
public meta import Lean.Elab.Tactic.Basic

/-!
# Proof-mode tactics

Tactics for proving weakest preconditions of `LoweredExpr`s in iris-lean's proof mode, modeled on
iris-lean's HeapLang tactics (whose own `wp_*` tactics only work for HeapLang). HeapLang is the
small example language that comes with Iris, which most Iris material uses; its tactics are the
usual way to step through a program in a proof. (The README's "Reading the Iris parts" section
explains proof mode, and weakest preconditions.)

Each tactic takes one or more steps of the program in the goal, so that a proof follows the
program's execution:

- `wp_value`: when the expression has completed, replace its weakest precondition with the
  postcondition applied to its outcome.
- `wp_pure`: take one head step that doesn't depend on, or change, the state.
- `wp_bind`: focus on the subexpression in evaluation position, if it hasn't completed, by binding
  over one evaluation context item.
- `wp_pures`: repeat the three above, stepping into the body of a running call, constructor or
  labeled statement (`dart_wp_enter`), until none applies. The goal is then either a
  postcondition, or a weakest precondition of an expression whose next step involves the state
  (or a run-time subtype check), wrapped in the evaluation context it came from.
- `wp_alloc ℓ H`: take the step of a declaration at the start of a block (or of the statements of a
  block with a value), introducing the new cell `ℓ` and its points-to `H`.
- `wp_let ℓ H`: take the step of a let expression whose initializer has evaluated, introducing the
  new cell `ℓ` of its variable and its points-to `H`.
- `wp_load H`: take the step of reading a variable or an instance variable, using the points-to
  `H` for the cell read. The value's dynamic type is proved automatically for the null object,
  booleans, integers, instances of classes and strings whose header is in the context, and values
  with a `HasDynamicType` hypothesis in the context. Pure side conditions (such as the subtype
  fact for the promotion check) are proved by `decide` or `rfl` when they can be, and otherwise
  left as goals after the main one.
- `wp_store H`: take the step of an assignment to a local variable, using the points-to `H` for
  the variable's cell, which afterwards holds the value assigned. If the variable may be `final`,
  the cell must be unassigned: that side condition is proved when the variable isn't `final`, or
  the cell is `.uninit`, and otherwise left as a goal after the main one.
- `wp_call hf`: take the step of a call of a top-level function whose arguments are all values,
  given the function table's declaration of it (`hf`). `dart_bind_params` then binds the formal
  parameters in the body, once their cells' locations are concrete.
- `wp_call_spec H`: take a call of a top-level function whose arguments are all values, using its
  specification `H` (a `FunSpec`).
- `wp_int_checked`: take the step of an arithmetic operator in integer mode `checked` whose result
  can't be computed by `rfl` (because its operands aren't concrete numbers), leaving the side
  condition that the result is in 64-bit range as a goal.
- `wp_loop_step`: unroll one iteration of a loop. Usually the loop invariant rule is more
  convenient: `wp_loop_inv I`.
- `wp_loop_inv I`: apply the loop invariant rule to a loop, with invariant `I`, leaving the goals
  that `I` holds before the loop, and that one iteration of the body preserves it.
- `wp_new hk hc`: take the step of an instance creation whose arguments are all values, given the
  tables' declarations of the constructor (`hk`) and its class (`hc`), introducing the new object.
  `wp_ctor_run hk` then takes the step of running the constructor.
- `wp_method hd hm`: take the step of a method call on an object whose arguments are all values,
  given its class's dispatch of the method's name (`hd`) and the member table's declaration of the
  member (`hm`). The object's header must be in the context.
- `wp_method_spec H hd hm`: take such a method call using the member's specification `H` (a
  `MemberSpec`).
- `wp_const ℓ Hl Hc`: take the step of a string constant, introducing its canonical object `ℓ`, a
  persistent points-to `Hl` for its cell, and `Hc : IsConst τ c ℓ`.
- `wp_concat cus ℓ H Hf`: take the step of a string concatenation whose parts are all values,
  given their string forms `cus`, introducing the new string `ℓ`, a persistent points-to `H` for
  its cell, and `Hf : Fresh τ ℓ`.

`wp_pures` also takes the steps of literals, constants that are the null object, booleans or
integers, returns, labeled statements and breaks (and the propagation of returns and breaks), the
body of a running call (`frame`) or constructor (`ctorFrame`) once it has completed, `super(args)`
and `this(args)` calls in initializer lists, and intrinsic checks, arithmetic, comparisons,
equality and `identical` whose answer `rfl` can compute. It takes the steps of assertions
(`assert` and `assertFail`) too, once it's known whether assertions are checked
(`P.assertsEnabled = true` or `= false`): by `rfl`, for a concrete `SemanticParams` instance, or
from a hypothesis in the Lean context. It doesn't run a loop, which it would unroll
forever. It reasons about the body of a running call (`frame`) or constructor (`ctorFrame`), or of
a labeled statement, separately from the outcome of the call, constructor or labeled statement: it
steps into the body (`tac_wp_frame`, `tac_wp_ctorFrame` and `tac_wp_labeled`), and once the body
has completed, takes the step out of it.

Steps that involve a run-time subtype check (cast expressions and is-expressions), or the state in
other ways (such as assignments to instance variables, getters and setters, `super` accesses, and
comparisons of strings), are taken by applying the laws in `PrimitiveLaws.lean` directly.

Each tactic works by applying a lemma whose conclusion is a proof-mode goal `Δ ⊢ WP e {{ Φ }}`
(where `Δ` is the proof mode's context of Iris hypotheses) for a particular shape of `e`, so that
Lean's unifier, rather than iris-lean's `iapply`, matches it against the goal. (`iapply` doesn't
unfold definitions such as `EctxItem.fill`.)

`wp_value`, `wp_pure`, `dart_wp_enter`, `wp_bind` and `wp_pures` find the step to take by
inspecting the goal: they look at how `e` is built, and apply the one lemma for that shape (see
"Taking steps by inspecting the goal" below). The other tactics are macros, each applying the
lemmas for the step it takes. Proofs could be made faster still by tactics that build proof terms
directly, or by taking many pure steps at once by computation; neither has been needed so far.
-/

namespace DartSemantics

open DartLang Iris Iris.BI Iris.ProgramLogic Iris.Std

variable {τ : Type}

local notation "Variable" => Variable (τ := τ)
local notation "Property" => Property (τ := τ)
local notation "Value" => Value (τ := τ)
local notation "LoweredExpr" => LoweredExpr (τ := τ)
local notation "Cell" => Cell (τ := τ)

/-! Rewrite rules that `dart_wp_tidy` uses to tidy goals after a step. -/

public theorem tidy_toExpr_normal (v : Value) :
    (DartLang.Outcome.normal v).toExpr = LoweredExpr.val v := rfl
public theorem tidy_toExpr_throwing (v : Value) :
    (DartLang.Outcome.throwing v).toExpr = LoweredExpr.throwing v := rfl
public theorem tidy_fill_nullCheck (m : LoweredExpr) :
    (EctxItem.nullCheck (τ := τ)).fill m = .nullCheck m := rfl
public theorem tidy_fill_as (T : τ) (m : LoweredExpr) : (EctxItem.as T).fill m = .as m T := rfl
public theorem tidy_fill_is (T : τ) (m : LoweredExpr) : (EctxItem.is T).fill m = .is m T := rfl
public theorem tidy_fill_cond (m₂ m₃ : LoweredExpr) (T : τ) (m : LoweredExpr) :
    (EctxItem.cond m₂ m₃ T).fill m = .cond m m₂ m₃ T := rfl
public theorem tidy_fill_propertyGet (p : Property) (T : τ) (m : LoweredExpr) :
    (EctxItem.propertyGet p T).fill m = .propertyGet m p T := rfl
public theorem tidy_fill_seq (m₂ m : LoweredExpr) : (EctxItem.seq m₂).fill m = .seq m m₂ := rfl
public theorem tidy_fill_variableSetAt (x : Variable) (ℓ : Loc) (m : LoweredExpr) :
    (EctxItem.variableSetAt x ℓ).fill m = .variableSetAt x ℓ m := rfl
public theorem tidy_toExpr_returning (v : Value) :
    (DartLang.Outcome.returning v).toExpr = LoweredExpr.returning v := rfl
public theorem tidy_fill_call (f : String) (vs : List Value) (ms : List LoweredExpr) (T : τ)
    (m : LoweredExpr) : (EctxItem.call f vs ms T).fill m = .call f (vs.map .val ++ m :: ms) T :=
  rfl
public theorem tidy_fill_ret (m : LoweredExpr) : (EctxItem.ret (τ := τ)).fill m = .ret m := rfl
public theorem tidy_fill_frame (T : τ) (m : LoweredExpr) : (EctxItem.frame T).fill m = .frame m T :=
  rfl
public theorem tidy_fill_check (kind : CheckKind) (m : LoweredExpr) :
    (EctxItem.check (τ := τ) kind).fill m = .check kind m := rfl
public theorem tidy_fill_checkEqL (m₂ m : LoweredExpr) :
    (EctxItem.checkEqL m₂).fill m = .checkEq m m₂ := rfl
public theorem tidy_fill_checkEqR (v₁ : Value) (m : LoweredExpr) :
    (EctxItem.checkEqR v₁).fill m = .checkEq (.val v₁) m := rfl
public theorem tidy_toExpr_breaking (l : String) :
    (DartLang.Outcome.breaking (τ := τ) l).toExpr = LoweredExpr.breaking l := rfl
public theorem tidy_fill_labeled (l : String) (m : LoweredExpr) :
    (EctxItem.labeled (τ := τ) l).fill m = .labeled l m := rfl
public theorem tidy_fill_intBinL (op : IntBinOp) (mode : Option IntMode) (m₂ m : LoweredExpr) :
    (EctxItem.intBinL op mode m₂).fill m = .intBin op mode m m₂ := rfl
public theorem tidy_fill_intBinR (op : IntBinOp) (mode : Option IntMode) (v₁ : Value)
    (m : LoweredExpr) : (EctxItem.intBinR op mode v₁).fill m = .intBin op mode (.val v₁) m := rfl
public theorem tidy_fill_intNeg (mode : Option IntMode) (m : LoweredExpr) :
    (EctxItem.intNeg (τ := τ) mode).fill m = .intNeg mode m := rfl
public theorem tidy_fill_primEqL (m₂ m : LoweredExpr) :
    (EctxItem.primEqL m₂).fill m = .primEq m m₂ := rfl
public theorem tidy_fill_primEqR (v₁ : Value) (m : LoweredExpr) :
    (EctxItem.primEqR v₁).fill m = .primEq (.val v₁) m := rfl
public theorem tidy_fill_new (k : String) (vs : List Value) (ms : List LoweredExpr) (T : τ)
    (m : LoweredExpr) : (EctxItem.new k vs ms T).fill m = .new k (vs.map .val ++ m :: ms) T :=
  rfl
public theorem tidy_fill_initCtorRecv (k : String) (args : List LoweredExpr) (m : LoweredExpr) :
    (EctxItem.initCtorRecv k args).fill m = .initCtor m k args := rfl
public theorem tidy_fill_initCtorArgs (v : Value) (k : String) (vs : List Value)
    (ms : List LoweredExpr) (m : LoweredExpr) :
    (EctxItem.initCtorArgs v k vs ms).fill m = .initCtor (.val v) k (vs.map .val ++ m :: ms) := rfl
public theorem tidy_fill_initFieldL (name : String) (m₂ m : LoweredExpr) :
    (EctxItem.initFieldL name m₂).fill m = .initField m name m₂ := rfl
public theorem tidy_fill_initFieldR (v₁ : Value) (name : String) (m : LoweredExpr) :
    (EctxItem.initFieldR v₁ name).fill m = .initField (.val v₁) name m := rfl
public theorem tidy_fill_propertySetL (name : String) (m₂ m : LoweredExpr) :
    (EctxItem.propertySetL name m₂).fill m = .propertySet m name m₂ := rfl
public theorem tidy_fill_propertySetR (v₁ : Value) (name : String) (m : LoweredExpr) :
    (EctxItem.propertySetR v₁ name).fill m = .propertySet (.val v₁) name m := rfl
public theorem tidy_fill_ctorFrame (m : LoweredExpr) :
    (EctxItem.ctorFrame (τ := τ)).fill m = .ctorFrame m := rfl
public theorem tidy_fill_methodCallRecv (name : String) (args : List LoweredExpr) (T : τ)
    (m : LoweredExpr) : (EctxItem.methodCallRecv name args T).fill m = .methodCall m name args T :=
  rfl
public theorem tidy_fill_methodCallArgs (v : Value) (name : String) (vs : List Value)
    (ms : List LoweredExpr) (T : τ) (m : LoweredExpr) :
    (EctxItem.methodCallArgs v name vs ms T).fill m =
      .methodCall (.val v) name (vs.map .val ++ m :: ms) T := rfl
public theorem tidy_fill_superCallRecv (name : String) (slot : Option String)
    (args : List LoweredExpr) (T : τ) (m : LoweredExpr) :
    (EctxItem.superCallRecv name slot args T).fill m = .superCall m name slot args T := rfl
public theorem tidy_fill_superCallArgs (v : Value) (name : String) (slot : Option String)
    (vs : List Value) (ms : List LoweredExpr) (T : τ) (m : LoweredExpr) :
    (EctxItem.superCallArgs v name slot vs ms T).fill m =
      .superCall (.val v) name slot (vs.map .val ++ m :: ms) T := rfl
public theorem tidy_fill_superGet (name : String) (slot : Option String) (T : τ)
    (m : LoweredExpr) : (EctxItem.superGet name slot T).fill m = .superGet m name slot T := rfl
public theorem tidy_fill_superSetL (name : String) (slot : Option String) (m₂ m : LoweredExpr) :
    (EctxItem.superSetL name slot m₂).fill m = .superSet m name slot m₂ := rfl
public theorem tidy_fill_superSetR (v₁ : Value) (name : String) (slot : Option String)
    (m : LoweredExpr) :
    (EctxItem.superSetR v₁ name slot).fill m = .superSet (.val v₁) name slot m :=
  rfl
public theorem tidy_fill_checkPromotion (T : τ) (m : LoweredExpr) :
    (EctxItem.checkPromotion T).fill m = .checkPromotion T m := rfl
public theorem tidy_fill_identicalL (m₂ m : LoweredExpr) :
    (EctxItem.identicalL m₂).fill m = .identical m m₂ := rfl
public theorem tidy_fill_identicalR (v₁ : Value) (m : LoweredExpr) :
    (EctxItem.identicalR v₁).fill m = .identical (.val v₁) m := rfl
public theorem tidy_fill_letIn (v : Variable) (m₂ m : LoweredExpr) :
    (EctxItem.letIn v m₂).fill m = .letIn v m m₂ := rfl
public theorem tidy_fill_concat (vs : List Value) (ms : List LoweredExpr) (m : LoweredExpr) :
    (EctxItem.concat vs ms).fill m = .concat (vs.map .val ++ m :: ms) := rfl
public theorem tidy_fill_assertFail (m : LoweredExpr) :
    (EctxItem.assertFail (τ := τ)).fill m = .assertFail (some m) := rfl
public theorem tidy_splitVals_nil : LoweredExpr.splitVals (τ := τ) [] = ([], []) := rfl
public theorem tidy_splitVals_val (v : Value) (ms : List LoweredExpr) :
    LoweredExpr.splitVals (.val v :: ms) =
      (v :: (LoweredExpr.splitVals ms).1, (LoweredExpr.splitVals ms).2) := rfl
public theorem tidy_splitVals_cons {m : LoweredExpr} (ms : List LoweredExpr)
    (h : ∀ v, m ≠ .val v) : LoweredExpr.splitVals (m :: ms) = ([], m :: ms) := by
  cases m <;> first | rfl | exact absurd rfl (h _)

variable [Γ : DartRuntimeTypeRepr τ]

/-! Head steps that `wp_pure` uses for the arguments of a call, and other lists of operands. -/

/--
An exception thrown by an argument of a call propagates out of the call: if the arguments split
into values, then throwing `v`, then the rest (`hsplit`), the call steps to throwing `v`.
-/
public theorem HeadStep.bubbleException_call [SemanticParams τ] {f : String}
    {args : List LoweredExpr} {T : τ} {vs : List Value} {v : Value} {ms : List LoweredExpr}
    {σ : State (τ := τ)} (hsplit : LoweredExpr.splitVals args = (vs, .throwing v :: ms)) :
    HeadStep (.call f args T) σ (.throwing v) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  subst h
  exact .bubbleException (Ki := .call f vs ms T)

/--
A return in an argument of a call propagates out of the call: if the arguments split into values,
then returning `v`, then the rest (`hsplit`), the call steps to returning `v`.
-/
public theorem HeadStep.bubbleReturn_call [SemanticParams τ] {f : String}
    {args : List LoweredExpr} {T : τ} {vs : List Value} {v : Value} {ms : List LoweredExpr}
    {σ : State (τ := τ)} (hsplit : LoweredExpr.splitVals args = (vs, .returning v :: ms)) :
    HeadStep (.call f args T) σ (.returning v) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  subst h
  exact .bubbleReturn (Ki := .call f vs ms T) rfl

/--
A break in an argument of a call propagates out of the call: if the arguments split into values,
then breaking out of `l`, then the rest (`hsplit`), the call steps to breaking out of `l`.
-/
public theorem HeadStep.bubbleBreak_call [SemanticParams τ] {f : String}
    {args : List LoweredExpr} {T : τ} {vs : List Value} {l : String} {ms : List LoweredExpr}
    {σ : State (τ := τ)} (hsplit : LoweredExpr.splitVals args = (vs, .breaking l :: ms)) :
    HeadStep (.call f args T) σ (.breaking l) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  subst h
  exact .bubbleBreak (Ki := .call f vs ms T) rfl rfl

/--
An exception thrown by an operand of an expression `F args` with a list of operands (an instance
creation, or the arguments of a call of a constructor or member) propagates out of it: if the
operands split into values, then throwing `v`, then the rest (`hsplit`), and `mk vs ms` is the
context item for that operand (`hmk`), then `F args` steps to throwing `v`.
-/
public theorem HeadStep.bubbleException_args [SemanticParams τ]
    {F : List LoweredExpr → LoweredExpr} {mk : List Value → List LoweredExpr → EctxItem (τ := τ)}
    (hmk : ∀ vs m ms, (mk vs ms).fill m = F (vs.map .val ++ m :: ms)) {args : List LoweredExpr}
    {vs : List Value} {v : Value} {ms : List LoweredExpr} {σ : State (τ := τ)}
    (hsplit : LoweredExpr.splitVals args = (vs, .throwing v :: ms)) :
    HeadStep (F args) σ (.throwing v) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  rw [← h, ← hmk]
  exact .bubbleException

/--
A return in an operand of an expression with a list of operands propagates out of it, as in
`bubbleException_args`, if the context item doesn't handle returns (`hret`).
-/
public theorem HeadStep.bubbleReturn_args [SemanticParams τ]
    {F : List LoweredExpr → LoweredExpr} {mk : List Value → List LoweredExpr → EctxItem (τ := τ)}
    (hmk : ∀ vs m ms, (mk vs ms).fill m = F (vs.map .val ++ m :: ms))
    (hret : ∀ vs ms, (mk vs ms).handlesReturn = false) {args : List LoweredExpr}
    {vs : List Value} {v : Value} {ms : List LoweredExpr} {σ : State (τ := τ)}
    (hsplit : LoweredExpr.splitVals args = (vs, .returning v :: ms)) :
    HeadStep (F args) σ (.returning v) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  rw [← h, ← hmk]
  exact .bubbleReturn (hret _ _)

/--
A break in an operand of an expression with a list of operands propagates out of it, as in
`bubbleException_args`, if the context item doesn't handle breaks (`hbrk`) or returns (`hret`).
-/
public theorem HeadStep.bubbleBreak_args [SemanticParams τ]
    {F : List LoweredExpr → LoweredExpr} {mk : List Value → List LoweredExpr → EctxItem (τ := τ)}
    (hmk : ∀ vs m ms, (mk vs ms).fill m = F (vs.map .val ++ m :: ms))
    (hbrk : ∀ l vs ms, (mk vs ms).handlesBreak l = false)
    (hret : ∀ vs ms, (mk vs ms).handlesReturn = false) {args : List LoweredExpr}
    {vs : List Value} {l : String} {ms : List LoweredExpr} {σ : State (τ := τ)}
    (hsplit : LoweredExpr.splitVals args = (vs, .breaking l :: ms)) :
    HeadStep (F args) σ (.breaking l) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  rw [← h, ← hmk]
  exact .bubbleBreak (hbrk _ _ _) (hret _ _)

/--
`super(args)` or `this(args)` in an initializer list, on the object at `ℓ`, runs the constructor on
it, once its arguments have completed normally with values `vs` (`hsplit`): `HeadStep.initCtor`,
with the arguments as they're written (`args`), rather than as `vs.map .val`, which Lean's unifier
can't match against a list written out element by element.
-/
public theorem HeadStep.initCtor_split [SemanticParams τ] {ℓ : Loc} {k : String}
    {args : List LoweredExpr} {vs : List Value} {σ : State (τ := τ)}
    (hsplit : LoweredExpr.splitVals args = (vs, [])) :
    HeadStep (.initCtor (.val (.obj ℓ)) k args) σ (.ctorRun ℓ k vs) σ := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact .initCtor

variable {hlc : HasLC} {GF : BundledGFunctors} [DartGS τ hlc GF] [P : SemanticParams τ]
-- (The type of `Φ` is spelled out because a local notation doesn't work in a `variable` binder; see
-- the same binder in `PrimitiveLaws.lean`.)
variable {s : Stuckness} {E : CoPset} {Φ : DartLang.Outcome (τ := τ) → IProp GF}
variable {Δ : IProp GF}

include hlc

open Iris.ProofMode (Entails')

/-! The proof-mode goal `Δ ⊢ P` is `Entails' Δ P`, so the tactic lemmas are stated with it. -/

/--
The proof-mode form of `wp_val`: to prove that `.val v` satisfies `Φ` from the hypotheses `Δ`, prove
`Φ (.normal v)` (`H`).
-/
public theorem tac_wp_val {v : Value} (H : Entails' Δ (Φ (.normal v))) :
    Entails' Δ (WP (LoweredExpr.val v) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_val v)

/--
The proof-mode form of `wp_throwing`: to prove that `.throwing v` satisfies `Φ` from the hypotheses
`Δ`, prove `Φ (.throwing v)` (`H`).
-/
public theorem tac_wp_throwing {v : Value} (H : Entails' Δ (Φ (.throwing v))) :
    Entails' Δ (WP (LoweredExpr.throwing v) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_throwing v)

/--
The proof-mode form of `wp_pure_step`: to prove that `e₁` satisfies `Φ` from the hypotheses `Δ`,
where `e₁` hasn't completed (`hv`) and in every state takes a head step to `e₂` that leaves the
state unchanged (`h`), prove that `e₂` satisfies `Φ` one step later (`H`).
-/
public theorem tac_wp_pure {e₁ e₂ : LoweredExpr} (hv : e₁.toOutcome? = none)
    (h : ∀ σ, HeadStep e₁ σ e₂ σ) (H : Entails' Δ iprop(▷ WP e₂ @ s; E {{ Φ }})) :
    Entails' Δ (WP e₁ @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_pure_step hv h)

/--
The proof-mode form of `wp_bind_item`, for an evaluation context item `Ki` whose hole holds an
expression `e` that hasn't completed (`_he`): to prove that `Ki.fill e` satisfies `Φ` from the
hypotheses `Δ`, prove that `e` satisfies the postcondition that plugging its outcome `o` back into
`Ki` satisfies `Φ` (`H`).
-/
public theorem tac_wp_bind (Ki : EctxItem (τ := τ)) {e : LoweredExpr} (_he : e.toOutcome? = none)
    (H : Entails' Δ (WP e @ s; E {{ o, WP (Ki.fill o.toExpr) @ s; E {{ Φ }} }})) :
    Entails' Δ (WP (Ki.fill e) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_bind_item Ki)

/--
The proof-mode form of `wp_blockDeclare`: to prove that a block that starts with a declaration of
`v` satisfies `Φ` from the hypotheses `Δ`, prove its premise (`H`).
-/
public theorem tac_wp_blockDeclare {v : Variable} {T : τ} {startsNull : Bool}
    {ms : List LoweredExpr}
    (H : Entails' Δ iprop(▷ (∀ ℓ, ℓ ↦ (if startsNull then .val .null else .uninit : Cell) -∗
        WP (LoweredExpr.block (LoweredExpr.resolveBlock v ℓ ms)) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.block (.declare v T startsNull :: ms)) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_blockDeclare

/--
The proof-mode form of `wp_blockExpr_declare`: to prove that a block with a value whose statements
start with a declaration of `v` satisfies `Φ` from the hypotheses `Δ`, prove its premise (`H`).
-/
public theorem tac_wp_blockExpr_declare {v : Variable} {T : τ} {startsNull : Bool}
    {ms : List LoweredExpr} {m : LoweredExpr}
    (H : Entails' Δ iprop(▷ (∀ ℓ, ℓ ↦ (if startsNull then .val .null else .uninit : Cell) -∗
        WP ((LoweredExpr.blockExpr ms m).resolve v ℓ) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.blockExpr (.declare v T startsNull :: ms) m) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_blockExpr_declare

/--
The proof-mode form of `wp_letIn`: to prove that a let expression whose initializer has evaluated
to `w` satisfies `Φ` from the hypotheses `Δ`, prove its premise (`H`).
-/
public theorem tac_wp_letIn {v : Variable} {w : Value} {m₂ : LoweredExpr}
    (H : Entails' Δ iprop(▷ (∀ ℓ, ℓ ↦ (.val w : Cell) -∗ WP (m₂.resolve v ℓ) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.letIn v (.val w) m₂) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_letIn

/--
The proof-mode form of `wp_varAt`, with the subtype fact as a pure premise (`⌜S ≤ T⌝`), after the
dynamic type: to prove that reading `x`, resolved to the cell at `ℓ`, satisfies `Φ` from the
hypotheses `Δ`, prove `wp_varAt`'s premises (`H`).
-/
public theorem tac_wp_load {x : Variable} {T S : τ} {ℓ : Loc} {dq : DFrac} {v : Value}
    (H : Entails' Δ iprop(HasDynamicType v S ∗ ⌜S ≤ T⌝ ∗ ▷ (ℓ ↦{dq} (.val v : Cell)) ∗
        ▷ ((ℓ ↦{dq} (.val v : Cell)) -∗ Φ (.normal v)))) :
    Entails' Δ (WP (LoweredExpr.varAt x T ℓ) @ s; E {{ Φ }}) := by
  refine (show Δ ⊢ _ from H).trans ?_
  iintro ⟨#Hty, %hST, Hl, HΦ⟩
  iapply wp_varAt hST
  isplitr
  · iexact Hty
  isplitl [Hl]
  · iexact Hl
  · iexact HΦ

/--
The proof-mode form of `wp_propertyGet_field`, with its pure facts as premises
(`⌜P.dispatch k p.name = some (.field iv)⌝` and `⌜fs.lookup iv = some ℓf⌝`, after the object's own
cell, and `⌜S ≤ T⌝`, after the dynamic type): to prove that reading property `p` of the object at
`ℓ` satisfies `Φ` from the hypotheses `Δ`, prove `wp_propertyGet_field`'s premises (`H`).
-/
public theorem tac_wp_load_field {ℓ ℓf : Loc} {p : Property} {k iv : String} {T C S : τ}
    {fs : List (String × Loc)} {dq : DFrac} {w : Value}
    (H : Entails' Δ iprop(ℓ ↦{.discard} (.object k C fs : Cell) ∗
        ⌜P.dispatch k p.name = some (.field iv)⌝ ∗ ⌜fs.lookup iv = some ℓf⌝ ∗
        HasDynamicType w S ∗ ⌜S ≤ T⌝ ∗ ▷ (ℓf ↦{dq} (.val w : Cell)) ∗
        ▷ ((ℓf ↦{dq} (.val w : Cell)) -∗ Φ (.normal w)))) :
    Entails' Δ (WP (LoweredExpr.propertyGet (.val (.obj ℓ)) p T) @ s; E {{ Φ }}) := by
  refine (show Δ ⊢ _ from H).trans ?_
  iintro ⟨#Hobj, %hd, %hf, #Hty, %hST, Hl, HΦ⟩
  iapply wp_propertyGet_field hd hf hST
  isplitr
  · iexact Hobj
  isplitr
  · iexact Hty
  isplitl [Hl]
  · iexact Hl
  · iexact HΦ

/--
The proof-mode form of `wp_variableSetAt`, with the points-to first (`H`), so that framing it
determines the cell, and then the facts that the cell isn't an object's own cell (`hc`) and, if
`x` is `final`, is unassigned (`hfin`): to prove that assigning `w` to `x`, resolved to the cell at
`ℓ`, satisfies `Φ` from the hypotheses `Δ`, prove `wp_variableSetAt`'s premises.
-/
public theorem tac_wp_store {x : Variable} {ℓ : Loc} {c : Cell} {w : Value}
    (H : Entails' Δ iprop(▷ (ℓ ↦ c) ∗ ▷ ((ℓ ↦ (.val w : Cell)) -∗ Φ (.normal w))))
    (hc : c.isVar = true) (hfin : x.isFinal = true → c = .uninit) :
    Entails' Δ (WP (LoweredExpr.variableSetAt x ℓ (.val w)) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_variableSetAt hc hfin)

/--
The proof-mode form of `wp_value` for an expression that is returning `v`: to prove that
`.returning v` satisfies `Φ` from the hypotheses `Δ`, prove `Φ (.returning v)` (`H`).
-/
public theorem tac_wp_returning {v : Value} (H : Entails' Δ (Φ (.returning v))) :
    Entails' Δ (WP (LoweredExpr.returning v) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_value' (v := DartLang.Outcome.returning v))

/--
The proof-mode form of `wp_bind_item` for the argument of a call in evaluation position: if the
arguments split into values `vs`, then an argument `m` that hasn't completed, then the rest `ms`
(`hsplit` and `_hm`), then to prove that the call satisfies `Φ` from the hypotheses `Δ`, prove
that `m` satisfies the postcondition that plugging its outcome `o` back into the call satisfies
`Φ` (`H`). (`wp_bind` finds the split by computing `LoweredExpr.splitVals`.)
-/
public theorem tac_wp_bind_call {f : String} {args : List LoweredExpr} {T : τ} {vs : List Value}
    {m : LoweredExpr} {ms : List LoweredExpr} (hsplit : LoweredExpr.splitVals args = (vs, m :: ms))
    (_hm : m.toOutcome? = none)
    (H : Entails' Δ (WP m @ s; E {{ o, WP ((EctxItem.call f vs ms T).fill o.toExpr) @ s; E
      {{ Φ }} }})) :
    Entails' Δ (WP (LoweredExpr.call f args T) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  subst h
  exact (show Δ ⊢ _ from H).trans (wp_bind_item (.call f vs ms T))

/--
The proof-mode form of `wp_call`, for a call whose arguments are all values `vs` (`hsplit`): to
prove that it satisfies `Φ` from the hypotheses `Δ`, where the function table declares `f` as `d`
(`hf`) with one formal parameter per argument (`hlen`), prove `wp_call`'s premise (`H`).
-/
public theorem tac_wp_call {f : String} {args : List LoweredExpr} {T : τ} {vs : List Value}
    {d : FunctionDecl (τ := τ)} (hsplit : LoweredExpr.splitVals args = (vs, []))
    (hf : P.functions f = some d) (hlen : d.params.length = vs.length)
    (H : Entails' Δ iprop(▷ (∀ ℓs, PointsToVals ℓs vs -∗
        WP (LoweredExpr.frame ((d.body.withIntMode (P.intModeOf f)).bindVariables
          (d.params.zip ℓs)) T) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.call f args T) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans (wp_call hf hlen)

/--
The proof-mode form of `FunSpec.wp_call`, for a call whose arguments are all values `vs`
(`hsplit`): to prove that it satisfies `Φ` from the hypotheses `Δ`, prove that `f` meets a
specification, its precondition holds, and its postcondition implies `Φ` (`H`).
-/
public theorem tac_wp_call_spec {f : String} {args : List LoweredExpr} {T : τ} {vs : List Value}
    {Pre : List Value → IProp GF} {Post : List Value → DartLang.Outcome (τ := τ) → IProp GF}
    {Φ : DartLang.Outcome (τ := τ) → IProp GF} (hsplit : LoweredExpr.splitVals args = (vs, []))
    (H : Entails' Δ iprop(FunSpec f Pre Post ∗ Pre vs ∗ ∀ o, Post vs o -∗ Φ o)) :
    Entails' Δ (WP (LoweredExpr.call f args T) {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans FunSpec.wp_call

/--
The proof-mode form of `wp_frame`: to prove that the body `m` of a running call satisfies `Φ` from
the hypotheses `Δ`, prove that `m` satisfies the postcondition that `Φ` holds, one step later, of
the call's outcome (`H`; see `framePost`).
-/
public theorem tac_wp_frame {m : LoweredExpr} {T : τ}
    (H : Entails' Δ (WP m @ s; E {{ o, framePost Φ o }})) :
    Entails' Δ (WP (LoweredExpr.frame m T) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_frame

/--
The proof-mode form of `wp_value` for an expression that is breaking out of labeled statement `l`:
to prove that `.breaking l` satisfies `Φ` from the hypotheses `Δ`, prove `Φ (.breaking l)` (`H`).
-/
public theorem tac_wp_breaking {l : String} (H : Entails' Δ (Φ (.breaking l))) :
    Entails' Δ (WP (LoweredExpr.breaking (τ := τ) l) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_value' (v := DartLang.Outcome.breaking l))

/--
The proof-mode form of `wp_labeled`: to prove that the labeled statement `l` with body `m`
satisfies `Φ` from the hypotheses `Δ`, prove that `m` satisfies the postcondition that `Φ` holds,
one step later, of the labeled statement's outcome (`H`; see `labeledPost`).
-/
public theorem tac_wp_labeled {l : String} {m : LoweredExpr}
    (H : Entails' Δ (WP m @ s; E {{ o, labeledPost l Φ o }})) :
    Entails' Δ (WP (LoweredExpr.labeled l m) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_labeled

/--
The proof-mode form of `wp_loop_inv`: to prove that a loop with body `m` satisfies `Φ` from the
hypotheses `Δ`, given an invariant `I`, prove that `Δ` gives `I` (`HI`), and that `I` makes the
body satisfy the postcondition that gives `I` back when it completes normally, and `Φ` otherwise
(`H`; see `loopInvPost`).
-/
public theorem tac_wp_loop_inv {m : LoweredExpr} (I : IProp GF) (HI : Entails' Δ I)
    (H : I ⊢ WP m @ s; E {{ o, loopInvPost I Φ o }}) :
    Entails' Δ (WP (LoweredExpr.loop m) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from HI).trans (wp_loop_inv I H)

/--
The proof-mode form of `wp_intBin`: to prove that a binary operator on integers `n₁` and `n₂`, in
integer mode `mode`, satisfies `Φ` from the hypotheses `Δ`, where its result is `v` (`h`), prove
that `Φ` holds of `v` one step later (`H`).
-/
public theorem tac_wp_intBin {op : IntBinOp} {mode : IntMode} {n₁ n₂ : Int} {v : Value}
    (h : op.eval mode n₁ n₂ = some v) (H : Entails' Δ iprop(▷ Φ (.normal v))) :
    Entails' Δ (WP (LoweredExpr.intBin (τ := τ) op (some mode) (.val (.int n₁)) (.val (.int n₂))) @
      s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_intBin h)

/--
`tac_wp_intBin` for an arithmetic operator in mode `checked`: to prove that it satisfies `Φ` from
the hypotheses `Δ`, where its exact result is `n` (`hn`, its result in mode `unbounded`), prove
that `n` is in 64-bit range (`hr`), and that `Φ` holds of `n` one step later (`H`).
-/
public theorem tac_wp_intBin_checked {op : IntBinOp} {n₁ n₂ n : Int}
    (hn : op.eval (τ := τ) .unbounded n₁ n₂ = some (.int n)) (hr : -2 ^ 63 ≤ n ∧ n < 2 ^ 63)
    (H : Entails' Δ iprop(▷ Φ (.normal (.int n)))) :
    Entails' Δ (WP (LoweredExpr.intBin (τ := τ) op (some .checked) (.val (.int n₁))
      (.val (.int n₂))) @ s; E {{ Φ }}) :=
  tac_wp_intBin (IntBinOp.eval_checked_of_range hn hr) H

/--
The proof-mode form of `wp_bind_item` for an operand in evaluation position of an expression
`F args` with a list of operands (an instance creation, or the arguments of a call of a constructor
or member): if the operands split into values `vs`, then an operand `m` that hasn't completed, then
the rest `ms` (`hsplit` and `_hm`), and `mk vs ms` is the context item for `m` (`hmk`), then to
prove that `F args` satisfies `Φ` from the hypotheses `Δ`, prove that `m` satisfies the
postcondition that plugging its outcome `o` back into the item satisfies `Φ` (`H`).
-/
public theorem tac_wp_bind_args {F : List LoweredExpr → LoweredExpr}
    {mk : List Value → List LoweredExpr → EctxItem (τ := τ)}
    (hmk : ∀ vs m ms, (mk vs ms).fill m = F (vs.map .val ++ m :: ms)) {args : List LoweredExpr}
    {vs : List Value} {m : LoweredExpr} {ms : List LoweredExpr}
    (hsplit : LoweredExpr.splitVals args = (vs, m :: ms)) (_hm : m.toOutcome? = none)
    (H : Entails' Δ (WP m @ s; E {{ o, WP ((mk vs ms).fill o.toExpr) @ s; E {{ Φ }} }})) :
    Entails' Δ (WP (F args) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit] at h
  rw [← h, ← hmk]
  exact (show Δ ⊢ _ from H).trans (wp_bind_item (mk vs ms))

/--
The proof-mode form of `wp_new`, for an instance creation whose arguments are all values `vs`
(`hsplit`): to prove that it satisfies `Φ` from the hypotheses `Δ`, where the constructor table
declares `k` as `d` (`hk`) and the class table declares its class as `c` (`hc`), prove `wp_new`'s
premise (`H`).
-/
public theorem tac_wp_new {k : String} {args : List LoweredExpr} {T : τ} {vs : List Value}
    {d : ConstructorDecl (τ := τ)} {c : ClassDecl (τ := τ)}
    (hsplit : LoweredExpr.splitVals args = (vs, [])) (hk : P.constructors k = some d)
    (hc : P.classes d.cls = some c)
    (H : Entails' Δ iprop(▷ (∀ ℓ ℓs, ⌜ℓs.length = c.instanceVariables.length⌝ -∗
        ℓ ↦{.discard} (.object d.cls c.type (c.instanceVariables.zip ℓs) : Cell) -∗
        PointsToUninit (τ := τ) ℓs -∗
        WP (LoweredExpr.seq (.ctorRun ℓ k vs) (.val (.obj ℓ))) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.new k args T) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans (wp_new hk hc)

/--
The proof-mode form of `wp_ctorRun`: to prove that running constructor `k` on the object at `ℓ`
satisfies `Φ` from the hypotheses `Δ`, where the constructor table declares `k` as `d` (`hk`) with
one formal parameter per argument (`hlen`), prove `wp_ctorRun`'s premise (`H`).
-/
public theorem tac_wp_ctorRun {ℓ : Loc} {k : String} {d : ConstructorDecl (τ := τ)}
    {vs : List Value} (hk : P.constructors k = some d) (hlen : d.params.length = vs.length)
    (H : Entails' Δ iprop(▷ (∀ ℓs, PointsToVals ℓs (.obj ℓ :: vs) -∗
        WP (LoweredExpr.ctorFrame (P.memberBody k d.cls (d.this :: d.params)
          (.block (d.initializers ++ [d.body])) ℓs)) @ s; E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.ctorRun ℓ k vs) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans (wp_ctorRun hk hlen)

/--
The proof-mode form of `wp_ctorFrame`: to prove that the initializers and body `m` of a running
constructor satisfy `Φ` from the hypotheses `Δ`, prove that `m` satisfies the postcondition that
`Φ` holds, one step later, of the constructor's outcome (`H`; see `ctorFramePost`).
-/
public theorem tac_wp_ctorFrame {m : LoweredExpr}
    (H : Entails' Δ (WP m @ s; E {{ o, ctorFramePost Φ o }})) :
    Entails' Δ (WP (LoweredExpr.ctorFrame m) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_ctorFrame

/--
The proof-mode form of `wp_methodCall`, for a method call on the object at `ℓ` whose arguments are
all values `vs` (`hsplit`): to prove that it satisfies `Φ` from the hypotheses `Δ`, where the
object's class `k` dispatches the method's name to member `key`, provided by `holder` (`hd`),
declared as `d` (`hm`) with one formal parameter per argument (`hlen`), prove `wp_methodCall`'s
premises (`H`).
-/
public theorem tac_wp_methodCall {ℓ : Loc} {name k key holder : String} {C : τ}
    {fs : List (String × Loc)} {d : MemberDecl (τ := τ)} {args : List LoweredExpr}
    {vs : List Value} {T : τ} (hsplit : LoweredExpr.splitVals args = (vs, []))
    (hd : P.dispatch k name = some (.proc key holder)) (hm : P.members key = some d)
    (hlen : d.params.length = vs.length)
    (H : Entails' Δ iprop(ℓ ↦{.discard} (.object k C fs : Cell) ∗
        ▷ (∀ ℓs, PointsToVals ℓs (.obj ℓ :: vs) -∗
          WP (LoweredExpr.frame (P.memberBody key holder (d.this :: d.params) d.body ℓs) T) @ s;
            E {{ Φ }}))) :
    Entails' Δ (WP (LoweredExpr.methodCall (.val (.obj ℓ)) name args T) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans (wp_methodCall hd hm hlen)

/--
The proof-mode form of `MemberSpec.wp_methodCall`, for a method call on the object at `ℓ` whose
arguments are all values `vs` (`hsplit`), where the object's class `k` dispatches the method's name
to member `key`, provided by `holder` (`hd`), declared as `d` (`hm`) with one formal parameter per
argument (`hlen`): to prove that it satisfies `Φ` from the hypotheses `Δ`, prove the object's
header, a specification of `key` (one step later), its precondition, and that its postcondition
implies `Φ` (`H`).
-/
public theorem tac_wp_method_spec {ℓ : Loc} {name k key holder : String} {C : τ}
    {fs : List (String × Loc)} {d : MemberDecl (τ := τ)} {args : List LoweredExpr}
    {vs : List Value} {T : τ} {Pre : List Value → IProp GF}
    {Post : List Value → DartLang.Outcome (τ := τ) → IProp GF}
    {Φ : DartLang.Outcome (τ := τ) → IProp GF} (hsplit : LoweredExpr.splitVals args = (vs, []))
    (hd : P.dispatch k name = some (.proc key holder)) (hm : P.members key = some d)
    (hlen : d.params.length = vs.length)
    (H : Entails' Δ iprop(ℓ ↦{.discard} (.object k C fs : Cell) ∗
        ▷ MemberSpec key holder Pre Post ∗ Pre (.obj ℓ :: vs) ∗
        ▷ (∀ o, Post (.obj ℓ :: vs) o -∗ Φ o))) :
    Entails' Δ (WP (LoweredExpr.methodCall (.val (.obj ℓ)) name args T) {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans (MemberSpec.wp_methodCall hd hm hlen)

/--
The proof-mode form of `wp_constant_string`: to prove that a string constant with code units `cu`
satisfies `Φ` from the hypotheses `Δ`, prove `wp_constant_string`'s premise (`H`).
-/
public theorem tac_wp_constant_string {cu : List UInt16}
    (H : Entails' Δ iprop(▷ (∀ ℓ, ℓ ↦{.discard} (.string cu : Cell) -∗
        IsConst τ (.string cu) ℓ -∗ Φ (.normal (.obj ℓ))))) :
    Entails' Δ (WP (LoweredExpr.constant (τ := τ) (.string cu)) @ s; E {{ Φ }}) :=
  (show Δ ⊢ _ from H).trans wp_constant_string

/--
The proof-mode form of `wp_concat`, for a string concatenation whose parts are all values `vs`
(`hsplit`): to prove that it satisfies `Φ` from the hypotheses `Δ`, prove `wp_concat`'s premises
(`H`).
-/
public theorem tac_wp_concat {args : List LoweredExpr} {vs : List Value}
    {cus : List (List UInt16)} (hsplit : LoweredExpr.splitVals args = (vs, []))
    (H : Entails' Δ iprop(StringParts vs cus ∗
        ▷ (∀ ℓ, ℓ ↦{.discard} (.string cus.flatten : Cell) -∗ Fresh τ ℓ -∗
          Φ (.normal (.obj ℓ))))) :
    Entails' Δ (WP (LoweredExpr.concat args) @ s; E {{ Φ }}) := by
  have h := LoweredExpr.splitVals_append args
  rw [hsplit, List.append_nil] at h
  subst h
  exact (show Δ ⊢ _ from H).trans wp_concat

end DartSemantics

-- The `tidy_*` rewrite rules (at the start of this file) are in the simp set `dart_wp_tidy` (see
-- `TidyAttr.lean`), which `dart_wp_tidy` uses.
attribute [dart_wp_tidy] DartSemantics.tidy_toExpr_normal DartSemantics.tidy_toExpr_throwing
  DartSemantics.tidy_toExpr_returning DartSemantics.tidy_toExpr_breaking
  DartSemantics.tidy_fill_nullCheck DartSemantics.tidy_fill_as DartSemantics.tidy_fill_is
  DartSemantics.tidy_fill_cond DartSemantics.tidy_fill_propertyGet DartSemantics.tidy_fill_seq
  DartSemantics.tidy_fill_variableSetAt DartSemantics.tidy_fill_call DartSemantics.tidy_fill_ret
  DartSemantics.tidy_fill_frame DartSemantics.tidy_fill_check DartSemantics.tidy_fill_checkEqL
  DartSemantics.tidy_fill_checkEqR DartSemantics.tidy_fill_labeled DartSemantics.tidy_fill_intBinL
  DartSemantics.tidy_fill_intBinR DartSemantics.tidy_fill_intNeg DartSemantics.tidy_fill_primEqL
  DartSemantics.tidy_fill_primEqR DartSemantics.tidy_fill_new DartSemantics.tidy_fill_initCtorRecv
  DartSemantics.tidy_fill_initCtorArgs DartSemantics.tidy_fill_initFieldL
  DartSemantics.tidy_fill_initFieldR DartSemantics.tidy_fill_propertySetL
  DartSemantics.tidy_fill_propertySetR DartSemantics.tidy_fill_ctorFrame
  DartSemantics.tidy_fill_methodCallRecv DartSemantics.tidy_fill_methodCallArgs
  DartSemantics.tidy_fill_superCallRecv DartSemantics.tidy_fill_superCallArgs
  DartSemantics.tidy_fill_superGet DartSemantics.tidy_fill_superSetL
  DartSemantics.tidy_fill_superSetR DartSemantics.tidy_fill_checkPromotion
  DartSemantics.tidy_fill_identicalL DartSemantics.tidy_fill_identicalR
  DartSemantics.tidy_fill_letIn DartSemantics.tidy_fill_concat DartSemantics.tidy_fill_assertFail
  DartSemantics.tidy_splitVals_nil DartSemantics.tidy_splitVals_val
  DartSemantics.tidy_splitVals_cons

-- Lemmas from Lean's standard library that `dart_wp_tidy` also uses.
attribute [dart_wp_tidy] ne_eq not_false_eq_true implies_true ite_true ite_false List.map_cons
  List.map_nil List.cons_append List.nil_append

/--
Tidy the goal after a step: reduce `Outcome.toExpr`, `EctxItem.fill`, `framePost`, `labeledPost`
and `loopInvPost`, the list operations that plugging into a call's arguments leaves, and
beta-reduce postconditions. Comparisons of string literals (such as the labels that `labeledPost`
compares, for a `break` out of an inner labeled statement) are decided by Lean's built-in
simplification procedures for them (`String.reduceEq`, `String.reduceNe` and `String.reduceBEq`),
which `simp only` doesn't use unless they're listed.

The rewrite rules are the lemmas in the simp set `dart_wp_tidy` (see `TidyAttr.lean`), which `simp`
indexes once, as they're tagged, rather than on every call; the simplification procedures are
listed explicitly.
-/
syntax "dart_wp_tidy" : tactic

macro_rules
  | `(tactic| dart_wp_tidy) =>
    `(tactic| try simp only [dart_wp_tidy, reduceCtorEq, ↓reduceIte, String.reduceEq,
      String.reduceNe, String.reduceBEq])

/--
Run `x` with `Iris.Wp.wp` (iris-lean's weakest precondition) and `Iris.ProofMode.Entails'` (proof
mode's form of `⊢`) *sealed*: while `x` runs, Lean's unifier treats them as opaque constants and
doesn't unfold their definitions. Some of the program-logic tactics below (such as `wp_alloc` and
`wp_load`) try more than one lemma against a goal `Δ ⊢ WP e {{ Φ }}`, or work through proof-mode
goals whose hypotheses mention `wp`, so some unifications fail because the shapes differ. Without
sealing, each failing attempt can unfold `wp` (a fixpoint) and `Entails'` before giving up, which
makes it many times slower than seeing at once that the shapes differ.

Sealing has a cost too: while a custom test for unfolding definitions is in force, Lean doesn't
use its cache of `whnf` results, and keeps its cache of unification results only for the duration
of the call. So the tactics that find their step by inspecting the goal (`wp_pures` and the
tactics it repeats), whose unifications succeed, run without it.

Rocq Iris seals `wp` for this reason; iris-lean currently doesn't, and a `module` file can't make
an imported constant irreducible (without `allowUnsafeReducibility`), so the sealing is done here,
only while these tactics run: `Lean.Meta.withCanUnfoldPred` replaces, for the duration of `x`, the
test the unifier uses to decide whether it may unfold a definition, and the test below says no for
these two constants and defers to Lean's default test (`canUnfoldDefault`) for everything else.
Outside these tactics, nothing changes.
-/
public meta def DartSemantics.withSealedWp {α : Type} (x : Lean.Elab.Tactic.TacticM α) :
    Lean.Elab.Tactic.TacticM α :=
  Lean.Meta.withCanUnfoldPred (fun cfg info => do
    if info.name == ``Iris.Wp.wp || info.name == ``Iris.ProofMode.Entails' then
      return false
    Lean.Meta.canUnfoldDefault cfg info) x

/--
`dart_seal_wp tacs` runs the tactics `tacs` with `wp` and `Entails'` sealed (see `withSealedWp`).
The `wp_*` tactics below other than `wp_value`, `wp_pure`, `dart_wp_enter`, `wp_bind` and
`wp_pures` run their steps this way.
-/
syntax (name := dartSealWp) "dart_seal_wp " tacticSeq : tactic

@[inherit_doc dartSealWp, tactic dartSealWp]
public meta def DartSemantics.evalDartSealWp : Lean.Elab.Tactic.Tactic := fun stx =>
  DartSemantics.withSealedWp (Lean.Elab.Tactic.evalTactic stx[1])

/-!
## Taking steps by inspecting the goal

`wp_value`, `wp_pure`, `dart_wp_enter`, `wp_bind` and `wp_pures` share one engine, written as
`meta` code: functions that run when a tactic runs, and inspect the goal as a Lean expression
(`Lean.Expr`). For a goal `Δ ⊢ WP e {{ Φ }}`, `stepsFor` looks at how `e` is built (which
constructor of `LoweredExpr` is at its head, and whether its operands have completed), and lists
the steps that can be taken, each as a short tactic that applies one lemma: for example, for
`.seq m₁ m₂` where `m₁` has completed normally, the pure head step `HeadStep.seq`; where `m₁` hasn't
completed, binding over the context item `.seq m₂`. Each tactic then runs the first step on the list
of the kind it takes (`StepKind`).

So no lemma is tried that can't apply, which is what made the earlier implementation (a `first`
over every lemma, about 150 for pure head steps alone) slow: each failing attempt costs a
unification. The lemmas themselves are applied by tactic syntax (`evalTactic` on a quotation such
as `` `(tactic| exact DartSemantics.HeadStep.seq) ``), so Lean's elaborator still works out their
implicit arguments, as it does for a hand-written proof.

A step can still fail even when the shapes match: for example, `HeadStep.intBin rfl` when the
operands aren't concrete numbers, or `HeadStep.blockCons` when the block's first element is an
unknown expression that might be a declaration. Each step runs inside `runAtomic`, which undoes it
if it fails, so `wp_pures` stops there cleanly, leaving the goal for a law or tactic that can take
the step (here, `wp_int_checked` or `wp_alloc`).

The steps run without sealing `wp` (see `withSealedWp`): since a step is only tried when the goal
has the right shape, its unification succeeds without unfolding `wp`, so sealing gains nothing,
and it can cost time, because Lean disables some of its caches while a custom test for unfolding
definitions is in force (`Lean.Meta.withCanUnfoldPred`).

The inspection skips the metadata annotations that tactics such as `simp` can leave around an
expression (`Lean.Expr.mdata`, removed by `consumeMData`), which don't change what it means.
-/

/--
The conclusion `Q` of a proof-mode goal `Entails' Δ Q` (iris-lean's form of `Δ ⊢ Q`), if `tgt` is
one. (This is code that runs when a tactic runs: it's `meta`, and it inspects the goal as a Lean
expression, `Lean.Expr`.)
-/
public meta def DartSemantics.proofModeConclusion? (tgt : Lean.Expr) : Option Lean.Expr :=
  let tgt := tgt.consumeMData
  if tgt.isAppOf ``Iris.ProofMode.Entails' then tgt.getAppArgs.back?.map (·.consumeMData)
  else none

/--
The expression `e` of a weakest precondition `WP e @ s; E {{ Φ }}`, if `q` is one. The weakest
precondition is an application of `Iris.Wp.wp`, the method of iris-lean's class `Wp`, to nine
arguments: four types (the logic, expressions, values and stuckness), the class instance, then
the stuckness `s`, the mask `E`, the expression `e` and the postcondition `Φ`.
-/
public meta def DartSemantics.wpExpr? (q : Lean.Expr) : Option Lean.Expr :=
  let q := q.consumeMData
  if q.isAppOfArity ``Iris.Wp.wp 9 then some q.appFn!.appArg!.consumeMData else none

public meta section

open Lean Elab Tactic

namespace DartSemantics

/--
How far an expression in the goal has got, judging only from how it's written: whether it has
completed (`val`, `throwing`, `returning` and `breaking`, the forms of `LoweredExpr` for the four
outcomes), hasn't (`running`: any other constructor of `LoweredExpr` is at its head), or can't be
told from how it's written (`unknown`: for example, a variable that stands for an expression, or
an application of a function such as `LoweredExpr.resolve` that hasn't been computed).
-/
inductive ExprState where
  /-- Hasn't completed: a constructor of `LoweredExpr` other than the four outcomes. -/
  | running
  /-- Has completed normally (`LoweredExpr.val`). -/
  | val
  /-- Is throwing (`LoweredExpr.throwing`). -/
  | throwing
  /-- Is returning (`LoweredExpr.returning`). -/
  | returning
  /-- Is breaking out of a labeled statement (`LoweredExpr.breaking`). -/
  | breaking
  /-- Can't be told from how the expression is written. -/
  | unknown
  deriving BEq, Inhabited

/--
How far expression `e` has got (see `ExprState`). `env` is Lean's environment of declarations, used
to tell whether the function at the head of `e` is a constructor.
-/
def exprState (env : Environment) (e : Expr) : ExprState :=
  match e.consumeMData.getAppFn with
  | .const ``DartLang.LoweredExpr.val _ => .val
  | .const ``DartLang.LoweredExpr.throwing _ => .throwing
  | .const ``DartLang.LoweredExpr.returning _ => .returning
  | .const ``DartLang.LoweredExpr.breaking _ => .breaking
  | .const c _ => if (env.find? c).any (·.isCtor) then .running else .unknown
  | _ => .unknown

/--
How far a list of operands (such as a call's arguments) has got, judging only from how it's
written: all of its elements have completed normally (`allVals`), the first that hasn't completed
normally has got as far as `st` (`first st`), or it can't be told (`unknown`: the list isn't
written out as a list of elements).
-/
inductive ArgsState where
  /-- Every element has completed normally. -/
  | allVals
  /-- The first element that hasn't completed normally has got as far as `st`. -/
  | first (st : ExprState)
  /-- The list isn't written out element by element. -/
  | unknown
  deriving Inhabited

/--
How far the list of operands `xs` has got (see `ArgsState`), walking it element by element: a list
written out is an application of `List.cons` to an element and the rest (its last two arguments),
ending in `List.nil`.
-/
partial def argsState (env : Environment) (xs : Expr) : ArgsState :=
  let xs := xs.consumeMData
  if xs.isAppOfArity ``List.nil 1 then .allVals
  else if xs.isAppOfArity ``List.cons 3 then
    match exprState env xs.appFn!.appArg! with
    | .val => argsState env xs.appArg!
    | st => .first st
  else .unknown

/--
The kinds of step that the engine takes, which decide which tactic takes them: `wp_value` takes
`value` steps, `wp_pure` `pure` ones, `dart_wp_enter` `enter` and `enterUnknown` ones, `wp_bind`
`bind` ones, and `wp_pures` all of them but `enterUnknown`.
-/
inductive StepKind where
  /-- Replace the weakest precondition of a completed expression with the postcondition. -/
  | value
  /-- Take a head step that doesn't depend on, or change, the state. -/
  | pure
  /-- Step into the body of a running call, constructor or labeled statement. -/
  | enter
  /--
  Step into the body of a running call, constructor or labeled statement, when it can't be told
  from how the body is written whether it has completed (for example, a variable that stands for
  the body, or a member's body that `dart_bind_params` hasn't computed yet). `dart_wp_enter` takes
  such a step, since writing it asks for one; `wp_pures` doesn't.
  -/
  | enterUnknown
  /-- Focus on the subexpression in evaluation position, by binding over a context item. -/
  | bind
  deriving BEq, Inhabited

/-- A step that can be taken, and the tactic that takes it. -/
abbrev Step := StepKind × TacticM Unit

/--
Run tactic `tac`, and say whether it succeeded. If it fails, everything it did is undone (the
state saved with `saveState` is restored), so that the goal is as it was. `withoutRecover` stops
the tactic framework from recovering from errors (by leaving goals unsolved, or filling in `sorry`)
rather than failing.
-/
def runAtomic (tac : TacticM Unit) : TacticM Bool := do
  let saved ← saveState
  try
    withoutRecover tac
    return true
  catch _ =>
    saved.restore
    return false

/--
The step of an expression that has completed: `thm` is `tac_wp_val`, `tac_wp_throwing`,
`tac_wp_returning` or `tac_wp_breaking`, whose premise (the postcondition applied to the outcome)
becomes the goal, which is then tidied.
-/
def valueStep (thm : Name) : Step :=
  (.value, do
    let thm := mkIdent thm
    evalTactic (← `(tactic| refine $thm ?_))
    evalTactic (← `(tactic| dart_wp_tidy)))

/--
A pure step, by the head step that `hs` proves (`tac_wp_pure`): the goal becomes the weakest
precondition of the expression it steps to, after removing the `▷`.
-/
def pureStep (hs : TacticM (TSyntax `tactic)) : Step :=
  (.pure, do
    evalTactic (← `(tactic|
      (apply DartSemantics.tac_wp_pure
       · rfl
       · intro _
         $(← hs)
       inext))))

/-- A pure step, by the head step that the term `t` is a proof of. -/
def pureExact (t : TacticM Term) : Step :=
  pureStep do `(tactic| exact $(← t))

/--
Bind over the context item `ki` (`tac_wp_bind`): the goal becomes the weakest precondition of the
subexpression in the hole, which is then tidied.
-/
def bindStep (ki : TacticM Term) : Step :=
  (.bind, do
    evalTactic (← `(tactic| refine DartSemantics.tac_wp_bind $(← ki) (by rfl) ?_))
    evalTactic (← `(tactic| dart_wp_tidy)))

/--
Step into the body of a running call, constructor or labeled statement, by `thm`
(`tac_wp_frame`, `tac_wp_ctorFrame` or `tac_wp_labeled`), as a step of kind `kind` (`enter`, or
`enterUnknown`). `apply`, unlike `refine`, elaborates the lemma before unifying its conclusion with
the goal, so the type representation `τ` is inferred from the goal.
-/
def enterStep (thm : Name) (kind : StepKind := .enter) : Step :=
  (kind, do
    let thm := mkIdent thm
    evalTactic (← `(tactic| apply $thm))
    evalTactic (← `(tactic| dart_wp_tidy)))

/--
The step that propagates an outcome `st` (throwing, returning or breaking) out of the context item
`ki` in which it is the hole (`bubbleException`, `bubbleReturn` and `bubbleBreak`). The side
conditions that `ki` doesn't handle a return or break are proved by `rfl`, except whether the body
of a labeled statement handles a break (`labeled`), which compares two labels and is proved by
`decide`.
-/
def bubbleSteps (ki : TacticM Term) (st : ExprState) (labeled : Bool := false) : Array Step :=
  match st with
  | .throwing => #[pureExact do `(DartSemantics.HeadStep.bubbleException (Ki := $(← ki)))]
  | .returning => #[pureExact do `(DartSemantics.HeadStep.bubbleReturn (Ki := $(← ki)) rfl)]
  | .breaking =>
    if labeled then
      #[pureExact do `(DartSemantics.HeadStep.bubbleBreak (Ki := $(← ki)) (by decide) rfl)]
    else
      #[pureExact do `(DartSemantics.HeadStep.bubbleBreak (Ki := $(← ki)) rfl rfl)]
  | _ => #[]

/--
The steps for an operand `m` in evaluation position, in the hole of context item `ki`: bind over
`ki` if `m` hasn't completed; propagate its outcome if it's throwing, returning or breaking; and
the steps `onVal` if it has completed normally.
-/
def operandSteps (env : Environment) (ki : TacticM Term) (m : Expr) (onVal : Array Step) :
    Array Step :=
  match exprState env m with
  | .running => #[bindStep ki]
  | .val => onVal
  | .unknown => #[]
  | st => bubbleSteps ki st

/--
The steps for a list of operands `args` of an expression `F args` (such as an instance creation),
given the context items for its operands as `mk vs ms` (see `tac_wp_bind_args`): bind over the
first operand that hasn't completed normally if it hasn't completed, propagate its outcome if it's
throwing, returning or breaking, and the steps `onVals` if every operand has completed normally.
-/
def argsSteps (env : Environment) (F mk : TacticM Term) (args : Expr) (onVals : Array Step) :
    Array Step :=
  match argsState env args with
  | .allVals => onVals
  | .unknown => #[]
  | .first .running => #[(.bind, do
      evalTactic (← `(tactic| refine DartSemantics.tac_wp_bind_args (F := $(← F))
        (mk := $(← mk)) (fun _ _ _ => rfl) (by rfl) (by rfl) ?_))
      evalTactic (← `(tactic| dart_wp_tidy)))]
  | .first .throwing => #[pureExact do
      `(DartSemantics.HeadStep.bubbleException_args (F := $(← F)) (mk := $(← mk))
        (fun _ _ _ => rfl) rfl)]
  | .first .returning => #[pureExact do
      `(DartSemantics.HeadStep.bubbleReturn_args (F := $(← F)) (mk := $(← mk))
        (fun _ _ _ => rfl) (fun _ _ => rfl) rfl)]
  | .first .breaking => #[pureExact do
      `(DartSemantics.HeadStep.bubbleBreak_args (F := $(← F)) (mk := $(← mk))
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) rfl)]
  | .first _ => #[]

/--
The steps for the arguments `args` of a call, as `argsSteps` does, with the call's own lemmas
(`tac_wp_bind_call` and the `HeadStep.bubble*_call` lemmas, whose context item, unlike the others,
is written with the call's function and type as separate arguments). A call whose arguments have
all completed normally has no step here (`wp_call` takes it).
-/
def callArgsSteps (env : Environment) (args : Expr) : Array Step :=
  match argsState env args with
  | .first .running => #[(.bind, do
      evalTactic (← `(tactic| refine DartSemantics.tac_wp_bind_call (by rfl) (by rfl) ?_))
      evalTactic (← `(tactic| dart_wp_tidy)))]
  | .first .throwing => #[pureExact `(DartSemantics.HeadStep.bubbleException_call rfl)]
  | .first .returning => #[pureExact `(DartSemantics.HeadStep.bubbleReturn_call rfl)]
  | .first .breaking => #[pureExact `(DartSemantics.HeadStep.bubbleBreak_call rfl)]
  | _ => #[]

/--
The last argument of `e`, if it's an application, and otherwise `e` itself (so that looking at an
operand that isn't written out, such as a variable, is harmless).
-/
def lastArg (e : Expr) : Expr :=
  (e.consumeMData.getAppArgs.back?.getD e).consumeMData

/--
The steps that can be taken for the expression `e` of a goal `Δ ⊢ WP e {{ Φ }}`, in the order to
try them. (For the body of a running call, constructor or labeled statement that hasn't completed,
both stepping into it and binding over it are listed: `wp_pures` steps in, and `wp_bind` binds. For
a body of which it can't be told whether it has completed, stepping into it is listed as an
`enterUnknown` step, which only `dart_wp_enter` takes.)
The arguments of `e` are counted from the end (`arg 0` is the last), since the first arguments of
a constructor of `LoweredExpr` are the type representation `τ` and its instance, which aren't
written in the source.

There are no steps for the forms whose next step involves the state, or a run-time subtype check,
once their operands have completed normally (such as `varAt`, `as`, `propertyGet`, `new`, `call`
and `letIn`), for a loop (which `wp_pures` would unroll forever), or for `unsupported`, which has no
step.
-/
def stepsFor (env : Environment) (e : Expr) : Array Step :=
  let args := e.getAppArgs
  let arg (i : Nat) : Expr := args[args.size - 1 - i]!.consumeMData
  let operand := operandSteps env
  let pexact := pureExact
  match e.getAppFn with
  | .const c _ =>
    match c with
    -- Completed expressions.
    | ``DartLang.LoweredExpr.val => #[valueStep ``DartSemantics.tac_wp_val]
    | ``DartLang.LoweredExpr.throwing => #[valueStep ``DartSemantics.tac_wp_throwing]
    | ``DartLang.LoweredExpr.returning => #[valueStep ``DartSemantics.tac_wp_returning]
    | ``DartLang.LoweredExpr.breaking => #[valueStep ``DartSemantics.tac_wp_breaking]
    -- Literals, declarations outside blocks, breaks and constants.
    | ``DartLang.LoweredExpr.null => #[pexact `(DartSemantics.HeadStep.null)]
    | ``DartLang.LoweredExpr.bool => #[pexact `(DartSemantics.HeadStep.bool)]
    | ``DartLang.LoweredExpr.int => #[pexact `(DartSemantics.HeadStep.int)]
    | ``DartLang.LoweredExpr.declare => #[pexact `(DartSemantics.HeadStep.declare)]
    | ``DartLang.LoweredExpr.brk => #[pexact `(DartSemantics.HeadStep.brk)]
    | ``DartLang.LoweredExpr.constant =>
      -- A string constant's value is an object in the heap (`wp_const` takes its step).
      if (arg 0).isAppOf ``DartLang.ConstValue.string then #[]
      else #[pexact `(DartSemantics.HeadStep.constant rfl)]
    -- Blocks. A declaration at the start is taken by `wp_alloc`.
    | ``DartLang.LoweredExpr.block => blockSteps (arg 0)
        `(DartSemantics.HeadStep.blockNil) `(tactic|
          (refine DartSemantics.HeadStep.blockCons ?_; intro _ _ _ h; cases h))
    | ``DartLang.LoweredExpr.blockExpr => blockSteps (arg 1)
        `(DartSemantics.HeadStep.blockExprNil) `(tactic|
          (refine DartSemantics.HeadStep.blockExprCons ?_; intro _ _ _ h; cases h))
    -- Bodies of running calls and constructors, and labeled statements.
    | ``DartLang.LoweredExpr.frame =>
      match exprState env (arg 1) with
      | .running => #[enterStep ``DartSemantics.tac_wp_frame, bindStep `(.frame _)]
      | .unknown => #[enterStep ``DartSemantics.tac_wp_frame .enterUnknown]
      | .val => #[pexact `(DartSemantics.HeadStep.frameVal)]
      | .returning => #[pexact `(DartSemantics.HeadStep.frameReturning)]
      | .throwing => bubbleSteps `(.frame _) .throwing
      | _ => #[]
    | ``DartLang.LoweredExpr.ctorFrame =>
      match exprState env (arg 0) with
      | .running => #[enterStep ``DartSemantics.tac_wp_ctorFrame, bindStep `(.ctorFrame)]
      | .unknown => #[enterStep ``DartSemantics.tac_wp_ctorFrame .enterUnknown]
      | .val => #[pexact `(DartSemantics.HeadStep.ctorFrameVal)]
      | .returning => #[pexact `(DartSemantics.HeadStep.ctorFrameReturning)]
      | .throwing => bubbleSteps `(.ctorFrame) .throwing
      | _ => #[]
    | ``DartLang.LoweredExpr.labeled =>
      match exprState env (arg 0) with
      | .running => #[enterStep ``DartSemantics.tac_wp_labeled, bindStep `(.labeled _)]
      | .unknown => #[enterStep ``DartSemantics.tac_wp_labeled .enterUnknown]
      | .val => #[pexact `(DartSemantics.HeadStep.labeledVal)]
      | .breaking =>
        -- A break out of this labeled statement, or else out of an outer one.
        #[pexact `(DartSemantics.HeadStep.labeledBreak)] ++
          bubbleSteps `(.labeled _) .breaking (labeled := true)
      | st => bubbleSteps `(.labeled _) st
    -- Assertions. Whether assertions are checked comes from the `SemanticParams` instance, when
    -- it's concrete (`rfl`), or from a hypothesis in the Lean context (`assumption`).
    | ``DartLang.LoweredExpr.assert =>
      #[pexact `(DartSemantics.HeadStep.assertDisabled (by first | rfl | assumption)),
        pexact `(DartSemantics.HeadStep.assertEnabled (by first | rfl | assumption))]
    | ``DartLang.LoweredExpr.assertFail =>
      let msg := arg 0
      if msg.isAppOf ``Option.none then #[pexact `(DartSemantics.HeadStep.assertFailNone)]
      else if msg.isAppOf ``Option.some then
        operand `(.assertFail) msg.appArg! #[pexact `(DartSemantics.HeadStep.assertFailSome)]
      else #[]
    -- One operand, with a pure step once it has completed normally.
    | ``DartLang.LoweredExpr.seq =>
      operand `(.seq _) (arg 1) #[pexact `(DartSemantics.HeadStep.seq)]
    | ``DartLang.LoweredExpr.ret =>
      operand `(.ret) (arg 0) #[pexact `(DartSemantics.HeadStep.ret)]
    | ``DartLang.LoweredExpr.nullCheck =>
      let m := arg 0
      let nullCheckNull := pexact `(DartSemantics.HeadStep.nullCheckNull)
      -- The operand isn't the null object (which `cases` proves for a concrete value).
      let nullCheck :=
        pureStep `(tactic| (refine DartSemantics.HeadStep.nullCheck ?_; intro h; cases h))
      operand `(.nullCheck) m <|
        match (lastArg m).getAppFn with
        | .const ``DartLang.Value.null _ => #[nullCheckNull]
        | .const c _ => if (env.find? c).any (·.isCtor) then #[nullCheck]
            else #[nullCheckNull, nullCheck]
        | _ => #[nullCheckNull, nullCheck]
    | ``DartLang.LoweredExpr.cond =>
      let m₁ := arg 3
      operand `(.cond _ _ _) m₁ <|
        let v := lastArg m₁
        let b := lastArg v
        let condTrue := pexact `(DartSemantics.HeadStep.condTrue)
        let condFalse := pexact `(DartSemantics.HeadStep.condFalse)
        -- A condition that isn't written as a value or a boolean may still compute to `true` or
        -- `false` (such as `decide (n < n)`, or a definition of a value); for a symbolic one,
        -- both steps fail, and `wp_pures` stops. Another kind of value has no step.
        match v.getAppFn with
        | .const ``DartLang.Value.bool _ =>
          if b.isConstOf ``Bool.true then #[condTrue]
          else if b.isConstOf ``Bool.false then #[condFalse]
          else #[condTrue, condFalse]
        | .const c _ => if (env.find? c).any (·.isCtor) then #[] else #[condTrue, condFalse]
        | _ => #[condTrue, condFalse]
    | ``DartLang.LoweredExpr.check =>
      operand `(.check _) (arg 0)
        #[pexact `(DartSemantics.HeadStep.checkPass rfl),
          pexact `(DartSemantics.HeadStep.checkFail rfl)]
    | ``DartLang.LoweredExpr.intNeg =>
      operand `(.intNeg _) (arg 0) #[pexact `(DartSemantics.HeadStep.intNeg rfl)]
    -- Two operands, evaluated left to right, with a pure step once both have completed normally.
    | ``DartLang.LoweredExpr.checkEq =>
      operand `(.checkEqL _) (arg 1) <| operand `(.checkEqR _) (arg 0)
        #[pexact `(DartSemantics.HeadStep.checkEqPass rfl),
          pexact `(DartSemantics.HeadStep.checkEqFail rfl)]
    | ``DartLang.LoweredExpr.intBin =>
      operand `(.intBinL _ _ _) (arg 1) <| operand `(.intBinR _ _ _) (arg 0)
        #[pexact `(DartSemantics.HeadStep.intBin rfl)]
    | ``DartLang.LoweredExpr.primEq =>
      operand `(.primEqL _) (arg 1) <| operand `(.primEqR _) (arg 0)
        #[pexact `(DartSemantics.HeadStep.primEq rfl)]
    | ``DartLang.LoweredExpr.identical =>
      operand `(.identicalL _) (arg 1) <| operand `(.identicalR _) (arg 0)
        #[pexact `(DartSemantics.HeadStep.identical rfl)]
    -- Operands of forms whose own step involves the state, or a run-time subtype check.
    | ``DartLang.LoweredExpr.as => operand `(.as _) (arg 1) #[]
    | ``DartLang.LoweredExpr.is => operand `(.is _) (arg 1) #[]
    | ``DartLang.LoweredExpr.propertyGet => operand `(.propertyGet _ _) (arg 2) #[]
    | ``DartLang.LoweredExpr.variableSetAt => operand `(.variableSetAt _ _) (arg 0) #[]
    | ``DartLang.LoweredExpr.letIn => operand `(.letIn _ _) (arg 1) #[]
    | ``DartLang.LoweredExpr.checkPromotion => operand `(.checkPromotion _) (arg 0) #[]
    | ``DartLang.LoweredExpr.superGet => operand `(.superGet _ _ _) (arg 3) #[]
    | ``DartLang.LoweredExpr.initField =>
      operand `(.initFieldL _ _) (arg 2) <| operand `(.initFieldR _ _) (arg 0) #[]
    | ``DartLang.LoweredExpr.propertySet =>
      operand `(.propertySetL _ _) (arg 2) <| operand `(.propertySetR _ _) (arg 0) #[]
    | ``DartLang.LoweredExpr.superSet =>
      operand `(.superSetL _ _ _) (arg 3) <| operand `(.superSetR _ _ _) (arg 0) #[]
    -- Lists of operands.
    | ``DartLang.LoweredExpr.call => callArgsSteps env (arg 1)
    | ``DartLang.LoweredExpr.new =>
      argsSteps env `((.new _ · _)) `((.new _ · · _)) (arg 1) #[]
    | ``DartLang.LoweredExpr.concat =>
      argsSteps env `((.concat ·)) `((.concat · ·)) (arg 0) #[]
    | ``DartLang.LoweredExpr.initCtor =>
      -- Once the receiver and arguments have completed normally, `super(args)` or `this(args)`
      -- runs the constructor on the receiver (if it's an object: `HeadStep.initCtor_split`).
      operand `(.initCtorRecv _ _) (arg 2) <|
        argsSteps env `((.initCtor (.val _) _ ·)) `((.initCtorArgs _ _ · ·)) (arg 0)
          -- `rfl` leaves the values as the computation of `splitVals` gave them, so they're then
          -- computed out (`dsimp`).
          #[(.pure, do
            (pexact `(DartSemantics.HeadStep.initCtor_split rfl)).2
            evalTactic (← `(tactic| try dsimp only [DartLang.LoweredExpr.splitVals])))]
    | ``DartLang.LoweredExpr.methodCall =>
      operand `(.methodCallRecv _ _ _) (arg 3) <|
        argsSteps env `((.methodCall (.val _) _ · _)) `((.methodCallArgs _ _ · · _)) (arg 1) #[]
    | ``DartLang.LoweredExpr.superCall =>
      operand `(.superCallRecv _ _ _ _) (arg 4) <|
        argsSteps env `((.superCall (.val _) _ _ · _)) `((.superCallArgs _ _ _ · · _)) (arg 1)
          #[]
    -- `var`, `varAt`, `variableSet`, `loop`, `ctorRun`, `unsupported`, and anything that isn't
    -- written as a constructor.
    | _ => #[]
  | _ => #[]
where
  /--
  The steps for a block (or block with a value) whose list of elements (or statements) is `ms`:
  `nil` once they've all run, and `cons` when the first isn't a declaration (which `cons` proves
  for a concrete first element).
  -/
  blockSteps (ms : Expr) (nil : TacticM Term) (cons : TacticM (TSyntax `tactic)) : Array Step :=
    if ms.isAppOfArity ``List.nil 1 then #[pureExact nil]
    else if ms.isAppOfArity ``List.cons 3 then
      if ms.appFn!.appArg!.consumeMData.isAppOf ``DartLang.LoweredExpr.declare then #[]
      else #[pureStep cons]
    else #[]

/--
Take the first step for the goal whose kind `accept` allows, if there is one, and say what kind of
step it took: `none` if the goal isn't a proof-mode goal `Δ ⊢ WP e {{ Φ }}`, or no such step can be
taken (in which case the goal is unchanged).
-/
def stepOnce (accept : StepKind → Bool) : TacticM (Option StepKind) := do
  if (← getGoals).isEmpty then return none
  let tgt ← instantiateMVars (← getMainTarget)
  let some q := proofModeConclusion? tgt | return none
  let some e := wpExpr? q | return none
  let env ← getEnv
  for (kind, tac) in stepsFor env e do
    if accept kind then
      if ← runAtomic tac then return some kind
  return none

/--
Take the first step for the goal whose kind `accept` allows (for the tactic `name`), or fail with
an error that says that no such step can be taken (`what`).
-/
def stepOnceOrFail (name : String) (accept : StepKind → Bool) (what : String) :
    TacticM Unit := do
  if (← stepOnce accept).isNone then
    throwError "{name}: {what}"

/--
Repeat taking a step of any kind, or removing a `▷` (by `inext`) from a goal that is one, until
neither can be done (for `wp_pures`).
-/
partial def wpPuresLoop : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let tgt ← instantiateMVars (← getMainTarget)
  let some q := proofModeConclusion? tgt | return
  if q.isAppOf ``Iris.BI.BIBase.later then
    if ← runAtomic (evalTactic (← `(tactic| inext))) then wpPuresLoop
  else if (← stepOnce (· != .enterUnknown)).isSome then wpPuresLoop

/--
Take every step that doesn't involve the state (see `wp_pures`): tidy the goal, then take steps
(`wpPuresLoop`).
-/
def wpPures : TacticM Unit := do
  evalTactic (← `(tactic| dart_wp_tidy))
  wpPuresLoop

end DartSemantics

end

/--
When the expression has completed, replace its weakest precondition with the postcondition applied
to its outcome.
-/
syntax (name := wpValue) "wp_value" : tactic

@[inherit_doc wpValue, tactic wpValue]
public meta def DartSemantics.evalWpValue : Lean.Elab.Tactic.Tactic := fun _ =>
  DartSemantics.stepOnceOrFail "wp_value" (· == .value) "the expression hasn't completed"

/--
Take one head step that doesn't depend on, or change, the state. Running a loop (`HeadStep.loop`)
isn't one of them: `wp_pures` would unroll it forever. Use the loop invariant rule (`wp_loop_inv`),
or `wp_loop_step` to unroll one iteration.
-/
syntax (name := wpPure) "wp_pure" : tactic

@[inherit_doc wpPure, tactic wpPure]
public meta def DartSemantics.evalWpPure : Lean.Elab.Tactic.Tactic := fun _ =>
  DartSemantics.stepOnceOrFail "wp_pure" (· == .pure) "no pure head step applies"

/--
Step into the body of a running call (`frame`), the initializers and body of a running constructor
(`ctorFrame`), or the body of a labeled statement (`labeled`), which hasn't completed, or of which
it can't be told from how it's written whether it has (such as a variable that stands for the
body): the goal becomes a weakest precondition of the body, whose postcondition is that the goal's
postcondition holds, one step later, of the outcome of the call, constructor or labeled statement
(`tac_wp_frame`, `tac_wp_ctorFrame` and `tac_wp_labeled`, with `framePost`, `ctorFramePost` and
`labeledPost` unfolded). (`wp_pures` only steps into a body that hasn't completed.)
-/
syntax (name := dartWpEnter) "dart_wp_enter" : tactic

@[inherit_doc dartWpEnter, tactic dartWpEnter]
public meta def DartSemantics.evalDartWpEnter : Lean.Elab.Tactic.Tactic := fun _ =>
  DartSemantics.stepOnceOrFail "dart_wp_enter" (fun k => k == .enter || k == .enterUnknown)
    "not a running call, constructor or labeled statement whose body hasn't completed"

/--
Focus on the subexpression in evaluation position, if it hasn't completed, by binding over one
evaluation context item (`tac_wp_bind`, or `tac_wp_bind_call` and `tac_wp_bind_args` for an
operand in a list). The body of a running call, constructor or labeled statement is in evaluation
position too: `wp_bind` binds over it, where `wp_pures` steps into it (`dart_wp_enter`).
-/
syntax (name := wpBind) "wp_bind" : tactic

@[inherit_doc wpBind, tactic wpBind]
public meta def DartSemantics.evalWpBind : Lean.Elab.Tactic.Tactic := fun _ =>
  DartSemantics.stepOnceOrFail "wp_bind" (· == .bind)
    "no subexpression in evaluation position that hasn't completed"

/--
Take every step that doesn't involve the state: repeat `wp_value`, `wp_pure`, `dart_wp_enter` and
`wp_bind` (preferring to step into a body rather than bind over it) until none applies. It only
steps into a body that hasn't completed, as written: not into one of which that can't be told (such
as a member's body that `dart_bind_params` hasn't computed yet), which `dart_wp_enter` on its own
does step into. When a body that it stepped into completes, the goal is the postcondition one step
later (`▷`);
`inext` then removes the `▷`, so that the steps after the call, constructor or labeled statement can
be taken too. It never fails: if no step can be taken, it leaves the goal as it is (after tidying
it).
-/
syntax (name := wpPures) "wp_pures" : tactic

@[inherit_doc wpPures, tactic wpPures]
public meta def DartSemantics.evalWpPures : Lean.Elab.Tactic.Tactic := fun _ =>
  DartSemantics.wpPures

/--
`dart_resolve_simp` simplifies the goal after variables have been resolved to cells (by a
declaration, a let expression, or binding a function's formal parameters): it computes
`LoweredExpr.resolve` and its helpers for lists of expressions (`resolveList`) and for the rest of
a block (`resolveBlock`, which stops at a redeclaration of the variable, so it needs whether a
statement declares it: `declaresVar`), and the conditionals that comparing variables leaves. It
also computes the other operations whose equation lemmas are in the simp set `dart_bind_simp`
(`bindVariables`, `withIntMode`, `withSuperclass` and `SemanticParams.memberBody`; see
`BindAttr.lean`, which explains why they come from a simp set rather than a list of definitions).
A comparison `(v == x) = true` (from `declaresVar`, and the disjunctions that `List.any` makes of
them) becomes `v = x` (`Bool.or_eq_true`, `beq_iff_eq`), the same form as `resolve`'s own
`if v = x`: `simp` closes it when `v` and `x` are the same, and otherwise a lemma `v ≠ x` passed
as an extra lemma (or a following `simp only [v_ne_x, ite_false]`) decides it; `decide := true`
decides comparisons that compute. (The `_root_` names are the propositional lemmas, not their
namesakes in `Iris.BI`.) `dart_resolve_simp [l₁, …]` also uses the lemmas `lᵢ`. `wp_alloc`,
`wp_let` and `dart_bind_params` use it, so that they simplify the same way.
-/
syntax "dart_resolve_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| dart_resolve_simp) => `(tactic| dart_resolve_simp [])
  | `(tactic| dart_resolve_simp [$extra,*]) => `(tactic|
    simp (config := { decide := true }) only [dart_bind_simp, List.any_cons, List.any_nil,
      Bool.or_false, Bool.false_or, Bool.true_or, Bool.or_true, Bool.or_eq_true, beq_iff_eq,
      _root_.or_true, _root_.true_or, _root_.or_false, _root_.false_or, ite_true, ite_false,
      Bool.false_eq_true, ↓reduceIte, $extra,*])

/--
`wp_alloc ℓ H` takes the step of a declaration at the start of a block (or of the statements of a
block with a value), introducing the new cell `ℓ` and its points-to `H`, and resolves the declared
variable in the rest of the block (and in the value, unless a later statement redeclares it).
-/
syntax "wp_alloc " ident ppSpace ident : tactic

macro_rules
  | `(tactic| wp_alloc $l $h) => `(tactic| dart_seal_wp
    ((first
       | refine DartSemantics.tac_wp_blockDeclare ?_
       | refine DartSemantics.tac_wp_blockExpr_declare ?_)
     inext
     iintro %$l $h:ident
     dart_resolve_simp))

/--
`wp_let ℓ H` takes the step of a let expression whose initializer has evaluated, introducing the
new cell `ℓ` of its variable and the cell's points-to `H`, and resolves the variable in the let
expression's body.
-/
syntax "wp_let " ident ppSpace ident : tactic

macro_rules
  | `(tactic| wp_let $l $h) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_letIn ?_
     inext
     iintro %$l $h:ident
     dart_resolve_simp))

/-- Prove that a value has a dynamic type: the null object, a boolean, an integer, an instance of a
class or a string whose header (a persistent points-to for its own cell) is in the context, or a
value with a `HasDynamicType` hypothesis in the context. -/
syntax "dart_dynamic_type" : tactic

macro_rules
  | `(tactic| dart_dynamic_type) => `(tactic| first
    | iapply DartSemantics.HasDynamicType.null
    | iapply DartSemantics.HasDynamicType.bool
    | iapply DartSemantics.HasDynamicType.int
    | (iapply DartSemantics.HasDynamicType.obj; iassumption)
    | (iapply DartSemantics.HasDynamicType.string; iassumption)
    | iassumption)

/--
Prove a pure side condition of a load: a subtype fact, or the lookup of an instance variable. If
neither `decide` nor `rfl` proves it (for example, a subtype fact about types that aren't
concrete), it's left as a goal, after the remaining goals.
-/
syntax "dart_load_side_condition" : tactic

macro_rules
  | `(tactic| dart_load_side_condition) =>
    `(tactic| (ipureintro; first | decide | rfl | rotate_left))

/--
Prove the dispatch side condition of a load of an instance variable: that the object's class
dispatches the property's name to the implicit getter of some instance variable. A hypothesis in
the Lean context saying so (`assumption`) also determines which instance variable it is. If
neither `decide`, `rfl` nor `assumption` proves it, it's left as a goal, after the remaining
goals; then so is the instance variable's lookup, which depends on it.
-/
syntax "dart_dispatch_side_condition" : tactic

macro_rules
  | `(tactic| dart_dispatch_side_condition) =>
    `(tactic| (ipureintro; first | decide | rfl | assumption | rotate_left))

/--
`wp_load H` takes the step of reading a variable, or an instance variable of an object, using the
points-to `H` for the cell read. The value's dynamic type comes from `dart_dynamic_type`, and the
pure side conditions (the subtype fact needed for the promotion check, and for an instance
variable, the dispatch of the property's name to it and its lookup) from
`dart_load_side_condition` and `dart_dispatch_side_condition`; any they can't prove are left as
goals after the main one. Afterwards, `H` is back in the context.
-/
syntax "wp_load " ident : tactic

macro_rules
  | `(tactic| wp_load $h) => `(tactic| dart_seal_wp
    (first
      | (apply DartSemantics.tac_wp_load
         iframe $h:ident
         isplitr
         · dart_dynamic_type
         isplitr
         dart_load_side_condition)
      | (apply DartSemantics.tac_wp_load_field
         iframe $h:ident
         isplitr
         · iassumption
         isplitr
         dart_dispatch_side_condition
         isplitr
         dart_load_side_condition
         isplitr
         · dart_dynamic_type
         isplitr
         dart_load_side_condition)
     inext
     iintro $h:ident
     dart_wp_tidy))

/--
`wp_store H` takes the step of an assignment to a local variable, using the points-to `H` for the
variable's cell. Afterwards, `H` is back in the context, saying that the cell holds the value
assigned. The side condition for `final` variables (`hfin` of `wp_variableSetAt`) is proved when
the variable isn't `final` or the cell is `.uninit`, and otherwise left as a goal after the main
one.
-/
syntax "wp_store " ident : tactic

macro_rules
  | `(tactic| wp_store $h) => `(tactic| dart_seal_wp
    (apply DartSemantics.tac_wp_store
     iframe $h:ident
     rotate_left
     · rfl
     first
       | (· intro h
            cases h)
       | (· intro _
            rfl)
       | rotate_left
     inext
     iintro $h:ident
     dart_wp_tidy))

/--
`wp_call hf` takes the step of a call of top-level function `f` whose arguments are all values,
using `hf : P.functions f = some d` (the function table's declaration of `f`). The number of
arguments is checked by `rfl`. Afterwards, the goal is `wp_call`'s premise without its `▷`: for
all locations `ℓs`, given the cells of the formal parameters (`PointsToVals ℓs vs`), the body
satisfies the postcondition.
-/
syntax "wp_call " term : tactic

macro_rules
  | `(tactic| wp_call $hf) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_call (by rfl) $hf (by rfl) ?_
     inext))

/--
`wp_call_spec H` takes a call of a top-level function `f` whose arguments are all values, using
the specification `H : FunSpec f Pre Post` in the context. Afterwards, the goal is the
precondition, and that the postcondition implies the goal's postcondition
(`Pre vs ∗ ∀ o, Post vs o -∗ Φ o`).
-/
syntax "wp_call_spec " ident : tactic

macro_rules
  | `(tactic| wp_call_spec $h) => `(tactic| dart_seal_wp
    (apply DartSemantics.tac_wp_call_spec (by rfl)
     isplitr
     · iexact $h:ident))

/--
`wp_loop_step` takes the step of a loop that runs its body once, and then the loop again (which
`wp_pures` doesn't take; see `wp_pure`).
-/
syntax "wp_loop_step" : tactic

macro_rules
  | `(tactic| wp_loop_step) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_pure rfl (fun _ => DartSemantics.HeadStep.loop) ?_
     inext))

/--
`wp_loop_inv I` applies the loop invariant rule (`tac_wp_loop_inv`) to a loop, with invariant `I`.
It leaves two goals: that the hypotheses give `I` (the invariant holds before the loop), and that
`I` makes the loop's body satisfy the postcondition that gives `I` back when the body completes
normally, and the loop's postcondition otherwise (one iteration preserves the invariant), with
`loopInvPost` unfolded.
-/
syntax "wp_loop_inv " term : tactic

macro_rules
  | `(tactic| wp_loop_inv $I) => `(tactic| dart_seal_wp
    ((apply DartSemantics.tac_wp_loop_inv $I) <;> dart_wp_tidy))

/--
`wp_int_checked` takes the step of an arithmetic operator on integers in mode `checked` whose
result `rfl` can't compute (because its operands aren't concrete numbers, say): it leaves the goal
that the exact result is in 64-bit range, and then the main goal, with the result.
-/
syntax "wp_int_checked" : tactic

macro_rules
  | `(tactic| wp_int_checked) => `(tactic| dart_seal_wp
    (apply DartSemantics.tac_wp_intBin_checked
     · rfl
     rotate_left
     inext
     dart_wp_tidy
     rotate_right))

/--
Bind the formal parameters of a function's body to their cells, after `wp_call` or in a proof of
`FunSpec.intro`'s premise, once the list of locations is concrete: compute
`(body.withIntMode mode).bindVariables (params.zip ℓs)`, setting the mode of each integer operator
in the body and resolving each parameter in the body to its cell. Likewise for the body of a member
or constructor (`SemanticParams.memberBody`), which also binds `this`, and fills in the `super`
slots. This is `dart_resolve_simp`, whose simp set `dart_bind_simp` computes these operations. When
resolving one parameter needs to tell it apart from another variable (a lemma `v ≠ x`), use
`dart_resolve_simp [v_ne_x, …]` instead.
-/
syntax "dart_bind_params" : tactic

macro_rules
  | `(tactic| dart_bind_params) => `(tactic|
    dart_resolve_simp)

/--
`wp_new hk hc` takes the step of an instance creation by constructor `k` whose arguments are all
values, using `hk : P.constructors k = some d` and `hc : P.classes d.cls = some c` (the tables'
declarations of the constructor and its class). Afterwards, the goal is `wp_new`'s premise without
its `▷`: for the new object's own cell at `ℓ` and its instance variables' cells at `ℓs`, given the
object's header, the number of cells, and their ownership (all uninitialized), running the
constructor and then evaluating to the object satisfies the postcondition.
-/
syntax "wp_new " term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| wp_new $hk $hc) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_new (by rfl) $hk $hc ?_
     inext))

/--
`wp_ctor_run hk` takes the step of running constructor `k` on an object, using
`hk : P.constructors k = some d`. The number of arguments is checked by `rfl`. Afterwards, the goal
is `wp_ctorRun`'s premise without its `▷`: for all locations `ℓs`, given the cells of `this` and the
formal parameters (`PointsToVals ℓs (.obj ℓ :: vs)`), the initializers and body satisfy the
postcondition.
-/
syntax "wp_ctor_run " term : tactic

macro_rules
  | `(tactic| wp_ctor_run $hk) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_ctorRun $hk (by rfl) ?_
     inext))

/--
`wp_method hd hm` takes the step of a method call on an object whose arguments are all values, using
`hd : P.dispatch k name = some (.proc key holder)` (the object's class's dispatch of the method's
name) and `hm : P.members key = some d` (the member table's declaration of the member). The
object's header must be in the context, and the number of arguments is checked by `rfl`.
Afterwards, the goal is `wp_methodCall`'s premise without its `▷`: for all locations `ℓs`, given the
cells of `this` and the formal parameters (`PointsToVals ℓs (.obj ℓ :: vs)`), the body satisfies the
postcondition.
-/
syntax "wp_method " term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| wp_method $hd $hm) => `(tactic| dart_seal_wp
    (apply DartSemantics.tac_wp_methodCall (by rfl) $hd $hm (by rfl)
     isplitr
     · iassumption
     inext))

/--
`wp_method_spec H hd hm` takes a method call on an object whose arguments are all values, using the
specification `H : MemberSpec key holder Pre Post` in the context of the member that the object's
class dispatches the method's name to (`hd : P.dispatch k name = some (.proc key holder)`, and
`hm : P.members key = some d`). The object's header must be in the context, and the number of
arguments is checked by `rfl`. Afterwards, the goal is the precondition, and that the postcondition
implies the goal's postcondition one step later (`Pre (.obj ℓ :: vs) ∗ ▷ ∀ o, Post … o -∗ Φ o`).
-/
syntax "wp_method_spec " ident ppSpace term:max ppSpace term:max : tactic

macro_rules
  | `(tactic| wp_method_spec $h $hd $hm) => `(tactic| dart_seal_wp
    (apply DartSemantics.tac_wp_method_spec (by rfl) $hd $hm (by rfl)
     isplitr
     · iassumption
     isplitr
     · inext
       iexact $h:ident))

/--
`wp_const ℓ Hl Hc` takes the step of a string constant, introducing the location `ℓ` of its
canonical object, a persistent points-to `Hl` saying that it's a string with the constant's code
units (`ℓ ↦{.discard} .string cu`), and `Hc` saying that it's the constant's canonical object
(`IsConst τ (.string cu) ℓ`).
-/
syntax "wp_const " ident ppSpace ident ppSpace ident : tactic

macro_rules
  | `(tactic| wp_const $l $hl $hc) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_constant_string ?_
     inext
     iintro %$l #$hl:ident #$hc:ident
     dart_wp_tidy))

/--
Prove `StringParts vs cus`, for parts `vs` and their string forms `cus` written out: a primitive
part's string form by `rfl`, and a string part's from a persistent points-to for its cell in the
context.
-/
syntax "dart_string_parts" : tactic

macro_rules
  | `(tactic| dart_string_parts) => `(tactic|
    (simp only [DartSemantics.StringParts, DartSemantics.StringPart]
     repeat' (first
       | itrivial
       | (ipureintro; rfl)
       | iassumption
       | isplitr)))

/--
`wp_concat cus ℓ H Hf` takes the step of a string concatenation whose parts are all values, whose
string forms are `cus` (proved by `dart_string_parts`), introducing the location `ℓ` of the new
string, its persistent points-to `H`, and `Hf` saying that it's newly allocated (`Fresh τ ℓ`).
-/
syntax "wp_concat " term:max ppSpace ident ppSpace ident ppSpace ident : tactic

macro_rules
  | `(tactic| wp_concat $cus $l $h $hf) => `(tactic| dart_seal_wp
    (refine DartSemantics.tac_wp_concat (cus := $cus) (by rfl) ?_
     dart_wp_tidy
     isplitr
     · dart_string_parts
     inext
     iintro %$l #$h:ident $hf:ident
     dart_wp_tidy))
