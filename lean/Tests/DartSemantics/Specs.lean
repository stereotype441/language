module
import DartSemantics
import DartLang.SimpleTypes

/-!
# Specs proved with the program logic

Weakest preconditions for small programs, on `SimpleType`, for every choice of `SemanticParams`.
They exercise the primitive laws and the proof-mode tactics (see `ProofMode.lean`). A larger
example with calls, and specifications of functions, is in `CallSpecs.lean`.

The spec of `{ x._f!; x._f }` is proved twice, to compare: once applying the laws for its four
reads by hand (45 lines of tactics, not counting comments), and once with `wp_load` (11 lines).
The program takes 10 steps; `wp_pures` takes the pure ones in both proofs.
-/

namespace DartSemantics.Tests.Specs

open DartLang SimpleType Iris Iris.BI Iris.ProgramLogic

local notation "LoweredExpr" => LoweredExpr (τ := SimpleType)
local notation "Variable" => Variable (τ := SimpleType)
local notation "Value" => Value (τ := SimpleType)
local notation "Outcome" => Outcome (τ := SimpleType)
local notation "Cell" => Cell (τ := SimpleType)

variable {hlc : HasLC} {GF : BundledGFunctors} [DartGS SimpleType hlc GF]
variable [P : SemanticParams SimpleType]

include hlc

/-- `{ null!; null }` throws, without touching the state. -/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType) [.nullCheck .null, .null]) {{ o,
    ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `true ? 1 : 2` evaluates to `1`: boolean and integer literals evaluate to their values. -/
example : ⊢@{IProp GF} WP (LoweredExpr.cond (τ := SimpleType) (.bool true) (.int 1) (.int 2) int)
    {{ o, ⌜o = DartLang.Outcome.normal (.int 1)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `Expect.equals(1, 1)` passes: it completes normally with the null object. -/
example : ⊢@{IProp GF} WP (LoweredExpr.checkEq (τ := SimpleType) (.int 1) (.int 1))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `Expect.isNull(true)` fails: it throws. -/
example : ⊢@{IProp GF} WP (LoweredExpr.check (τ := SimpleType) .isNull (.bool true))
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .expectFailed)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
The body `{ return 1; 2; }` of a running call (`frame`) makes the call complete normally with `1`:
the return propagates out of the block, and `wp_frame` turns it into completing normally.
`wp_pures` steps into the body, and back out of the call once the body has completed.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.frame (τ := SimpleType) (.block [.ret (.int 1), .int 2])
    int) {{ o, ⌜o = DartLang.Outcome.normal (.int 1)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
A call of `int one() { return 1; }` returns `1`, for every function table that declares `one` that
way (`hf`). `wp_call` takes the call's step, and the body then runs with no parameters.
-/
example
    (hf : SemanticParams.functions "one" = some ⟨[], LoweredExpr.ret (τ := SimpleType) (.int 1)⟩) :
    ⊢@{IProp GF} WP (LoweredExpr.call (τ := SimpleType) "one" [] int)
      {{ o, ⌜o = DartLang.Outcome.normal (.int 1)⌝ }} := by
  iintro
  wp_call hf
  iintro %ℓs Hls
  rcases ℓs with _ | ⟨ℓ, ℓs⟩
  · dart_bind_params
    wp_pures
    ipureintro
    trivial
  · simp only [PointsToVals]
    iexfalso
    iexact Hls

/-- `L: { break L; 1; }` completes normally: the break skips the rest of the labeled statement. -/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled (τ := SimpleType) "L" (.block [.brk "L", .int 1]))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
`L: { C: { break L; } 1; }` completes normally: `break L` propagates out of the inner labeled
statement `C` (whose label `wp_pures` sees is different), and skips the rest of `L`.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled (τ := SimpleType) "L"
    (.block [.labeled "C" (.brk "L"), .int 1]))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
`while (true) { break; }` completes normally. In the lowered form, the loop's body is inside the
labeled statement `C` (which `continue` would break out of), and the `break` breaks out of the
labeled statement `L` around the loop, through `C`. The loop invariant is trivial: the body never
completes normally.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled (τ := SimpleType) "L"
    (.loop (.cond (.bool true) (.labeled "C" (.block [.brk "L"])) (.brk "L") Null)))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  wp_loop_inv iprop(True)
  · ipureintro
    trivial
  · iintro -
    wp_pures
    ipureintro
    trivial

/-- `-(2 * 3) < 1 + 2` evaluates to `true`, in any integer mode, here `checked`. -/
example : ⊢@{IProp GF} WP (LoweredExpr.intBin (τ := SimpleType) .lt (some .checked)
    (.intNeg (some .checked) (.intBin .mul (some .checked) (.int 2) (.int 3)))
    (.intBin .add (some .checked) (.int 1) (.int 2)))
    {{ o, ⌜o = DartLang.Outcome.normal (.bool true)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
`n + 1`, in mode `checked`, evaluates to `n + 1` if `n` is small enough (`h`). `wp_int_checked`
leaves the side condition that the result is in 64-bit range.
-/
example (n : Int) (h : 0 ≤ n ∧ n < 100) :
    ⊢@{IProp GF} WP (LoweredExpr.intBin (τ := SimpleType) .add (some .checked) (.int n) (.int 1))
      {{ o, ⌜o = DartLang.Outcome.normal (.int (n + 1))⌝ }} := by
  iintro
  wp_pures
  wp_int_checked
  · omega
  · ipureintro
    trivial

/-- A local variable of type `bool`. -/
def b : Variable := { name := "b", type := bool }

/--
`{ bool b = true; while (b) { b = false; } }` completes normally. The loop is proved with the loop
invariant rule (the `wp_loop_inv` tactic): the invariant is that `b` holds some boolean.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare b bool false, .variableSet b (.bool true),
      .labeled "L" (.loop (.cond (.var b bool) (.variableSet b (.bool false)) (.brk "L") Null))])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓ Hl
  wp_pures
  wp_store Hl
  wp_pures
  wp_loop_inv iprop(∃ v, ℓ ↦ (.val (.bool v) : Cell))
  · iexists true
    iexact Hl
  · iintro ⟨%v, Hl⟩
    wp_pures
    wp_load Hl
    cases v
    · -- `b` is `false`: the loop breaks out of `L`, and the program completes.
      wp_pures
      ipureintro
      trivial
    · -- `b` is `true`: the body sets it to `false`, and the invariant holds again.
      wp_pures
      wp_store Hl
      inext
      iexists false
      iexact Hl

def x : Variable := { name := "x", type := ObjectQ }

/-- `{ Object? x; x! }` throws: a declared nullable variable starts out null. -/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare x ObjectQ true, .nullCheck (.var x ObjectQ)]) {{ o,
    ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  wp_alloc ℓ Hl
  wp_pures
  wp_load Hl
  wp_pures
  ipureintro
  trivial

/--
`{ Object? x; x = true; x! }` completes normally: after the assignment, `x` holds `true`, so the
null check succeeds.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare x ObjectQ true, .variableSet x (.bool true), .nullCheck (.var x ObjectQ)])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓ Hl
  wp_pures
  wp_store Hl
  wp_pures
  wp_load Hl
  wp_pures
  ipureintro
  trivial

/-- A `final` local variable, with type `Object?`. -/
def z : Variable := { name := "z", type := ObjectQ, isFinal := true }

/--
`{ final Object? z; z = true; z! }` completes normally: a `final` variable starts out unassigned
(flow analysis sets `startsNull` to `false`), so it can be assigned once.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare z ObjectQ false, .variableSet z (.bool true), .nullCheck (.var z ObjectQ)])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓ Hl
  wp_pures
  wp_store Hl
  wp_pures
  wp_load Hl
  wp_pures
  ipureintro
  trivial

/-- A promotable property. -/
def f : Property (τ := SimpleType) := ⟨"_f", ObjectQ, true⟩

/--
`{ x._f!; x._f }`, where parameter `x` (at `ℓ`) refers to an object of class `C` and type `int` (at
`ℓo`) whose instance variable `_f` (at `ℓf`) holds `true`, completes normally, and leaves the cells
as they were, if `C` dispatches `_f` to the instance variable (`hd`). The second read is promoted
to `Object`, which the promotion check verifies.
-/
example (ℓ ℓo ℓf : Loc) (hd : P.dispatch "C" "_f" = some (.field "_f")) :
    {{ ℓ ↦ (.val (.obj ℓo) : Cell) ∗ ℓo ↦{.discard} (.object "C" int [("_f", ℓf)] : Cell) ∗
        ℓf ↦ (.val (.bool true) : Cell) }}
      (LoweredExpr.block (τ := SimpleType)
        [.nullCheck (.propertyGet (.varAt x ObjectQ ℓ) f ObjectQ),
          .propertyGet (.varAt x ObjectQ ℓ) f Object])
    {{ RET .normal .null; ℓ ↦ (.val (.obj ℓo) : Cell) ∗ ℓf ↦ (.val (.bool true) : Cell) }} := by
  iintro %Φ ⟨Hl, #Ho, Hf⟩ HΦ
  wp_pures
  -- Read `x`.
  iapply DartSemantics.wp_varAt (v := .obj ℓo) (S := int) (by decide)
  isplitr
  · iapply HasDynamicType.obj
    iexact Ho
  isplitl [Hl]
  · iexact Hl
  inext
  iintro Hl
  wp_pures
  -- Read `x._f`, of static type `Object?`.
  iapply DartSemantics.wp_propertyGet_field (fs := [("_f", ℓf)]) (w := .bool true)
    (S := SimpleType.bool) hd rfl (by decide)
  isplitr
  · iexact Ho
  isplitr
  · iapply HasDynamicType.bool
  isplitl [Hf]
  · iexact Hf
  inext
  iintro Hf
  -- `true!`, then the rest of the block.
  wp_pures
  -- Read `x` again.
  iapply DartSemantics.wp_varAt (v := .obj ℓo) (S := int) (by decide)
  isplitr
  · iapply HasDynamicType.obj
    iexact Ho
  isplitl [Hl]
  · iexact Hl
  inext
  iintro Hl
  wp_pures
  -- Read `x._f`, promoted to `Object`.
  iapply DartSemantics.wp_propertyGet_field (fs := [("_f", ℓf)]) (w := .bool true)
    (S := SimpleType.bool) hd rfl (by decide)
  isplitr
  · iexact Ho
  isplitr
  · iapply HasDynamicType.bool
  isplitl [Hf]
  · iexact Hf
  inext
  iintro Hf
  wp_pures
  iapply HΦ
  iframe Hl
  iexact Hf

/-- The same spec, proved with the `wp_load` tactic for the reads. -/
example (ℓ ℓo ℓf : Loc) (hd : P.dispatch "C" "_f" = some (.field "_f")) :
    {{ ℓ ↦ (.val (.obj ℓo) : Cell) ∗ ℓo ↦{.discard} (.object "C" int [("_f", ℓf)] : Cell) ∗
        ℓf ↦ (.val (.bool true) : Cell) }}
      (LoweredExpr.block (τ := SimpleType)
        [.nullCheck (.propertyGet (.varAt x ObjectQ ℓ) f ObjectQ),
          .propertyGet (.varAt x ObjectQ ℓ) f Object])
    {{ RET .normal .null; ℓ ↦ (.val (.obj ℓo) : Cell) ∗ ℓf ↦ (.val (.bool true) : Cell) }} := by
  iintro %Φ ⟨Hl, #Ho, Hf⟩ HΦ
  wp_pures
  wp_load Hl
  wp_load Hf
  wp_pures
  wp_load Hl
  wp_load Hf
  wp_pures
  iapply HΦ
  iframe Hl
  iexact Hf

/--
`x is int ? x : null`, where parameter `x` refers to an object of type `int`, evaluates to `x`,
read in the first branch with `x` promoted to `int`.
-/
example (ℓ ℓo : Loc) (fs : List (String × Loc)) :
    {{ ℓ ↦ (.val (.obj ℓo) : Cell) ∗ ℓo ↦{.discard} (.object "C" int fs : Cell) }}
      (LoweredExpr.cond (τ := SimpleType) (.is (.varAt x ObjectQ ℓ) int) (.varAt x int ℓ) .null
        ObjectQ)
    {{ RET .normal (.obj ℓo); ℓ ↦ (.val (.obj ℓo) : Cell) }} := by
  iintro %Φ ⟨Hl, #Ho⟩ HΦ
  wp_pures
  wp_load Hl
  -- The is-expression's run-time check.
  iapply DartSemantics.wp_is (S := int) (b := true) rfl
  isplitr
  · iapply HasDynamicType.obj
    iexact Ho
  inext
  wp_pures
  wp_load Hl
  iapply HΦ
  iexact Hl


/-! ### Strings, constants and `==` -/

/--
`{ Object? x; x = "a"; x; }` completes normally: the read of `x`, which holds a string, gets the
string's dynamic type from its header (see `dart_dynamic_type`).
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare x ObjectQ true, .variableSet x (.constant (.string [97])), .var x ObjectQ])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓx Hx
  wp_pures
  wp_const ℓs Hs Hic
  wp_store Hx
  wp_pures
  wp_load Hx
  wp_pures
  ipureintro
  trivial

/-- Constants that are the null object, a boolean or an integer evaluate to themselves. -/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.constant .null, .constant (.bool true), .constant (.int 3)])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- The same, for one constant, with the law `wp_constant_prim` applied by hand. -/
example : ⊢@{IProp GF} WP (LoweredExpr.constant (τ := SimpleType) (.int 3))
    {{ o, ⌜o = DartLang.Outcome.normal (.int 3)⌝ }} := by
  iintro
  iapply wp_constant_prim rfl
  inext
  ipureintro
  rfl

/-- `Expect.equals("a", "b")` fails: the strings' code units are different. -/
example : ⊢@{IProp GF} WP (LoweredExpr.checkEq (τ := SimpleType) (.constant (.string [97]))
    (.constant (.string [98])))
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .expectFailed)⌝ }} := by
  iintro
  wp_pures
  wp_const ℓa Ha Hica
  wp_pures
  wp_const ℓb Hb Hicb
  iapply wp_checkEq_string_fail (cu₁ := [97]) (cu₂ := [98]) (by decide)
  iframe Ha Hb
  inext
  ipureintro
  rfl

/--
`"a" == null` is `false`: a string is unequal to the null object, without running user code
(`PrimEq.string_prim`, and the general law `wp_primEq_gen`).
-/
example : ⊢@{IProp GF} WP (LoweredExpr.primEq (τ := SimpleType) (.constant (.string [97])) .null)
    {{ o, ⌜o = DartLang.Outcome.normal (.bool false)⌝ }} := by
  iintro
  wp_pures
  wp_const ℓa Ha Hic
  wp_pures
  iapply wp_primEq_gen
  isplitr
  · iapply PrimEq.string_prim rfl $$ Ha
  inext
  ipureintro
  rfl

/--
For an instance of a class at `ℓ` (whose header is `Hh`), `c == null` is `false`, and so is
`1 == c`: `==` with the null object is `identical`, and `int`'s `==` is false for an instance of
another class, so the instance's `operator ==` isn't called (`PrimEq.inst_null` and
`PrimEq.prim_inst`).
-/
example (ℓ : Loc) :
    ℓ ↦{.discard} (.object "C" Object [] : Cell) ⊢@{IProp GF}
      WP (LoweredExpr.cond (τ := SimpleType) (.primEq (.val (.obj ℓ)) .null) (.int 0)
        (.primEq (.int 1) (.val (.obj ℓ))) bool)
      {{ o, ⌜o = DartLang.Outcome.normal (.bool false)⌝ }} := by
  iintro #Hh
  wp_pures
  iapply wp_primEq_gen
  isplitr
  · iapply PrimEq.inst_null $$ Hh
  inext
  wp_pures
  iapply wp_primEq_gen
  isplitr
  · iapply PrimEq.prim_inst rfl $$ Hh
  inext
  ipureintro
  rfl

/--
`Expect.equals(c, null)` fails, for an instance of a class at `ℓ` (`wp_checkEq_fail_gen`).
-/
example (ℓ : Loc) :
    ℓ ↦{.discard} (.object "C" Object [] : Cell) ⊢@{IProp GF}
      WP (LoweredExpr.checkEq (τ := SimpleType) (.val (.obj ℓ)) .null)
      {{ o, ⌜o = DartLang.Outcome.throwing (.error .expectFailed)⌝ }} := by
  iintro #Hh
  wp_pures
  iapply wp_checkEq_fail_gen
  isplitr
  · iapply PrimEq.inst_null $$ Hh
  inext
  ipureintro
  rfl

/--
A new string isn't the canonical object of a constant, even with the same code units:
`!identical("a", "${"a"}")` (`IsConst.ne_fresh`).
-/
example : ⊢@{IProp GF} WP (LoweredExpr.identical (τ := SimpleType) (.constant (.string [97]))
    (.concat [.constant (.string [97])]))
    {{ o, ⌜o = DartLang.Outcome.normal (.bool false)⌝ }} := by
  iintro
  wp_pures
  wp_const ℓa Ha Hic
  wp_pures
  wp_const ℓa' Ha' Hic'
  wp_concat [[97]] ℓn Hn Hf
  ihave %hne := IsConst.ne_fresh (τ := SimpleType) (GF := GF) $$ [$Hic $Hf]
  wp_pures
  ipureintro
  simp [hne]


/-! ### Assertions -/

/--
When assertions aren't checked (`h`), `assert(null!, null!)` completes normally, evaluating neither
its condition nor its message.
-/
example (h : P.assertsEnabled = false) :
    ⊢@{IProp GF} WP (LoweredExpr.assert (τ := SimpleType) (.nullCheck .null)
      (some (.nullCheck .null))) {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
When assertions are checked (`h`), `assert(true); assert(true, null!);` completes normally: a
passing assertion doesn't evaluate its message.
-/
example (h : P.assertsEnabled = true) :
    ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
      [.assert (.bool true) none, .assert (.bool true) (some (.nullCheck .null))])
      {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- When assertions are checked (`h`), `assert(false)` throws. -/
example (h : P.assertsEnabled = true) :
    ⊢@{IProp GF} WP (LoweredExpr.assert (τ := SimpleType) (.bool false) none)
      {{ o, ⌜o = DartLang.Outcome.throwing (.error .assertionFailed)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
When assertions are checked (`h`), `assert(false, 1 + 2)` evaluates its message, and then throws.
-/
example (h : P.assertsEnabled = true) :
    ⊢@{IProp GF} WP (LoweredExpr.assert (τ := SimpleType) (.bool false)
      (some (.intBin .add (some .checked) (.int 1) (.int 2))))
      {{ o, ⌜o = DartLang.Outcome.throwing (.error .assertionFailed)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
When assertions are checked (`h`), `assert(false, null!)` throws the exception that evaluating its
message throws, which propagates out of the failing assertion.
-/
example (h : P.assertsEnabled = true) :
    ⊢@{IProp GF} WP (LoweredExpr.assert (τ := SimpleType) (.bool false) (some (.nullCheck .null)))
      {{ o, ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial


/-! ### Blocks with a value -/

/-- A local variable `y` of type `int`. -/
def yInt : Variable := { name := "y", type := int }

/-- A local variable `t` of type `int`, as the CFE's lowering of a cascade introduces. -/
def tInt : Variable := { name := "t", type := int }

/--
`{ 1; 2; } => 3` runs its statements, and then evaluates to its value, `3` (`blockExprCons` and
`blockExprNil`).
-/
example : ⊢@{IProp GF} WP (LoweredExpr.blockExpr (τ := SimpleType) [.int 1, .int 2] (.int 3))
    {{ o, ⌜o = DartLang.Outcome.normal (.int 3)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `{ null!; 2; } => 3` throws: the exception propagates out of the block with a value. -/
example : ⊢@{IProp GF} WP (LoweredExpr.blockExpr (τ := SimpleType) [.nullCheck .null, .int 2]
    (.int 3)) {{ o, ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
`{ int y; y = 4; } => y` evaluates to `4`: `wp_alloc` takes the step of the declaration, and
resolves `y` in the rest of the statements and in the value.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.blockExpr (τ := SimpleType)
    [.declare yInt int false, .variableSet yInt (.int 4)] (.var yInt int))
    {{ o, ⌜o = DartLang.Outcome.normal (.int 4)⌝ }} := by
  iintro
  wp_alloc ℓ Hy
  wp_pures
  wp_store Hy
  wp_pures
  wp_load Hy
  ipureintro
  trivial

/--
`{ int y; y = 1; Expect.equals({ int y; y = 2; } => y, 2); Expect.equals(y, 1); }` completes
normally: the block with a value declares its own `y`, which shadows the outer one, so its value
reads the inner cell, and the outer `y` keeps its value.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare yInt int false, .variableSet yInt (.int 1),
      .checkEq (.blockExpr [.declare yInt int false, .variableSet yInt (.int 2)] (.var yInt int))
        (.int 2),
      .checkEq (.var yInt int) (.int 1)])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓ₁ Hy₁
  wp_pures
  wp_store Hy₁
  wp_pures
  wp_alloc ℓ₂ Hy₂
  wp_pures
  wp_store Hy₂
  wp_pures
  wp_load Hy₂
  wp_pures
  wp_load Hy₁
  wp_pures
  ipureintro
  trivial

omit hlc P in
/-- The variables `t` and `y` are different. -/
theorem t_ne_y : tInt ≠ yInt := by simp [tInt, yInt]

/--
`{ int y; y = 1; Expect.equals({ int t; t = 2; } => y, 1); }` completes normally: the block with a
value declares a different variable, `t`, so its value reads the outer `y`. Resolving `y` in the
block with a value needs to know that `t` isn't `y` (`t_ne_y`), since a declaration of `y` there
would shadow it.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.declare yInt int false, .variableSet yInt (.int 1),
      .checkEq (.blockExpr [.declare tInt int false, .variableSet tInt (.int 2)] (.var yInt int))
        (.int 1)])
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_alloc ℓy Hy
  simp only [t_ne_y, ite_false]
  wp_pures
  wp_store Hy
  wp_pures
  wp_alloc ℓt Ht
  wp_pures
  wp_store Ht
  wp_pures
  wp_load Hy
  wp_pures
  ipureintro
  trivial

/--
The shape of the CFE's lowering of a cascade, `let t = 5 in { Expect.equals(t, 5); } => t`,
evaluates to `5`.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.letIn (τ := SimpleType) tInt (.int 5)
    (.blockExpr [.checkEq (.var tInt int) (.int 5)] (.var tInt int)))
    {{ o, ⌜o = DartLang.Outcome.normal (.int 5)⌝ }} := by
  iintro
  wp_pures
  wp_let ℓ Ht
  wp_pures
  wp_load Ht
  wp_pures
  wp_load Ht
  ipureintro
  trivial

/-!
### Binding parameters

`dart_bind_params` and `dart_resolve_simp` compute the binding of a function's or member's
parameters to their cells completely, however many there are.
-/

/-- A parameter `x` of type `int`. -/
def xInt : Variable := { name := "x", type := int }

/-- A member's `this`. -/
def thisV : Variable := { name := "this", type := ObjectQ }

/-- A member's parameter `a` of type `int`. -/
def argV : Variable := { name := "a", type := int }

omit hlc P in
/-- The variables `y` and `x` are different. -/
theorem y_ne_x : yInt ≠ xInt := by simp [yInt, xInt]

omit hlc P in
/-- The variables `a` and `this` are different. -/
theorem arg_ne_this : argV ≠ thisV := by simp [argV, thisV]

omit hlc P in
/--
The body of `int first(int x, int y) => x;`, with both parameters bound: `x` is resolved to its
cell, and binding `y` leaves it alone, without a lemma that `x` and `y` are different.
-/
example (ℓx ℓy : Loc) :
    (LoweredExpr.var (τ := SimpleType) xInt int).bindVariables ([xInt, yInt].zip [ℓx, ℓy]) =
      .varAt xInt int ℓx := by
  dart_bind_params

omit hlc P in
/--
The body of `int add(int x, int y) => x + y;` in integer mode `checked`, with both parameters
bound: binding `x` needs to know that `y` isn't `x` (`y_ne_x`).
-/
example (ℓx ℓy : Loc) :
    ((LoweredExpr.intBin (τ := SimpleType) .add none (.var xInt int) (.var yInt int)).withIntMode
      .checked).bindVariables ([xInt, yInt].zip [ℓx, ℓy]) =
      .intBin .add (some .checked) (.varAt xInt int ℓx) (.varAt yInt int ℓy) := by
  dart_resolve_simp [y_ne_x]

omit hlc in
/--
The body of a method `m(int a) { return a; }` of a class `C`, ready to run (`memberBody`): `this`
and `a` are bound to their cells.
-/
example (ℓt ℓa : Loc) :
    P.memberBody "C.m" "C" [thisV, argV] (.ret (.var argV int)) [ℓt, ℓa] =
      .ret (.varAt argV int ℓa) := by
  dart_resolve_simp [arg_ne_this]

omit hlc P in
/-- `dart_resolve_simp` also resolves variables under a binder. -/
example (ℓx : Loc) :
    ∀ (_h : True), (LoweredExpr.var (τ := SimpleType) xInt int).resolve xInt ℓx =
      .varAt xInt int ℓx := by
  dart_resolve_simp

/-!
### The stepping tactics

`wp_pures` (and `wp_value`, `wp_pure` and `wp_bind`) find the step to take by inspecting the goal.
These examples check the forms that the specs above don't reach: propagating an outcome out of the
operands of the forms for objects, `super`, let expressions, strings and failing assertions; the
step of `super(args)` once its receiver and arguments have completed; stopping cleanly when a step
can't be taken; and each tactic on its own.
-/

omit hlc P in
/--
The expression `m` in the evaluation position of an operand of each of the forms for instance
creations, calls of functions, constructors and methods, instance variable initializers and
property assignments,
`super` accesses, let expressions, getter results, string concatenations and failing assertions,
nested inside one another, on the object at `ℓ`: each operand before `m`'s is a value, or the
literal `1`, which completes normally first.
-/
def nestRight (ℓ : Loc) (m : LoweredExpr) : LoweredExpr :=
  .new "K" [.int 1, .call "f" [.int 1, .initCtor (.val (.obj ℓ)) "K" [.methodCall (.val (.obj ℓ))
    "m" [.superCall (.val (.obj ℓ)) "m" none [.initField (.val (.obj ℓ)) "f"
      (.propertySet (.val (.obj ℓ)) "f" (.superSet (.val (.obj ℓ)) "f" none
        (.superGet (.letIn tInt (.checkPromotion int (.assertFail (some (.concat [.int 1, m]))))
          (.int 1)) "f" none int)))] int] int]] int] int

omit hlc P in
/--
The expression `m` in the receiver position of each of the forms for constructor, method and
`super` method calls, instance variable initializers, and property and `super` property
assignments, nested inside one another.
-/
def nestLeft (m : LoweredExpr) : LoweredExpr :=
  .superSet (.propertySet (.initField (.superCall (.methodCall (.initCtor m "K" []) "m" [] int)
    "m" none [] int) "f" (.int 1)) "f" (.int 1)) "f" none (.int 1)

/-- An exception propagates out of every operand position of `nestRight`. -/
example (ℓ : Loc) : ⊢@{IProp GF} WP (nestRight ℓ (.nullCheck .null))
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  simp only [nestRight]
  wp_pures
  ipureintro
  trivial

/-- An exception propagates out of every receiver position of `nestLeft`. -/
example : ⊢@{IProp GF} WP (nestLeft (.nullCheck .null))
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .typeError)⌝ }} := by
  iintro
  simp only [nestLeft]
  wp_pures
  ipureintro
  trivial

/--
A return propagates out of every operand position of `nestRight`, up to the body of the running
call, which then completes normally with the returned value.
-/
example (ℓ : Loc) : ⊢@{IProp GF} WP (LoweredExpr.frame (nestRight ℓ (.ret (.int 2))) int)
    {{ o, ⌜o = DartLang.Outcome.normal (.int 2)⌝ }} := by
  iintro
  simp only [nestRight]
  wp_pures
  ipureintro
  trivial

/--
A break propagates out of every operand position of `nestRight`, up to its labeled statement,
which then completes normally.
-/
example (ℓ : Loc) : ⊢@{IProp GF} WP (LoweredExpr.labeled "L" (nestRight ℓ (.brk "L")))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  simp only [nestRight]
  wp_pures
  ipureintro
  trivial

/--
A return propagates out of every receiver position of `nestLeft`, up to the body of the running
call, which then completes normally with the returned value.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.frame (nestLeft (.ret (.int 2))) int)
    {{ o, ⌜o = DartLang.Outcome.normal (.int 2)⌝ }} := by
  iintro
  simp only [nestLeft]
  wp_pures
  ipureintro
  trivial

/--
A break propagates out of every receiver position of `nestLeft`, up to its labeled statement,
which then completes normally.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled "L" (nestLeft (.brk "L")))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  simp only [nestLeft]
  wp_pures
  ipureintro
  trivial

/--
`super(1)` in an initializer list, on the object at `ℓ`, runs constructor `K` on it, once its
receiver and argument have completed (`HeadStep.initCtor`).
-/
example (ℓ : Loc) (Φ : DartLang.Outcome (τ := SimpleType) → IProp GF) :
    WP (LoweredExpr.ctorRun (τ := SimpleType) ℓ "K" [.int 1]) {{ Φ }} ⊢
      WP (LoweredExpr.initCtor (τ := SimpleType) (.val (.obj ℓ)) "K" [.int 1]) {{ Φ }} := by
  iintro H
  wp_pures
  iexact H

/--
With arguments `0` and `1, 2`, `super(args)` runs the constructor too.
-/
example (ℓ : Loc) (Φ : DartLang.Outcome (τ := SimpleType) → IProp GF) :
    WP (LoweredExpr.ctorRun (τ := SimpleType) ℓ "K" []) {{ Φ }} ∗
        WP (LoweredExpr.ctorRun (τ := SimpleType) ℓ "K" [.int 1, .int 2]) {{ Φ }} ⊢
      WP (LoweredExpr.initCtor (τ := SimpleType) (.val (.obj ℓ)) "K" []) {{ Φ }} ∗
        WP (LoweredExpr.initCtor (τ := SimpleType) (.val (.obj ℓ)) "K" [.int 1, .int 2])
          {{ Φ }} := by
  iintro ⟨H₀, H₂⟩
  isplitl [H₀]
  · wp_pures
    iexact H₀
  · wp_pures
    iexact H₂

omit hlc P in
/-- A value whose definition is the boolean `true`. -/
def myBoolVal : DartLang.Value (τ := SimpleType) := .bool true

/--
A conditional whose condition is a value that isn't written as a boolean, but computes to `true`
(`myBoolVal`), evaluates its first branch.
-/
example : ⊢@{IProp GF}
    WP (LoweredExpr.cond (τ := SimpleType) (.val myBoolVal) (.int 1) (.int 2) int)
      {{ o, ⌜o = DartLang.Outcome.normal (.int 1)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `Expect.isTrue(true)` passes. -/
example : ⊢@{IProp GF} WP (LoweredExpr.check (τ := SimpleType) .isTrue (.bool true))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/-- `Expect.equals(1, 2)` fails: it throws. -/
example : ⊢@{IProp GF} WP (LoweredExpr.checkEq (τ := SimpleType) (.int 1) (.int 2))
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .expectFailed)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

/--
`b ? 1 : 2`, for a boolean `b` that isn't known: `wp_pures` stops at the conditional, and takes
the rest of the steps once `b` is known.
-/
example (b : Bool) : ⊢@{IProp GF} WP (LoweredExpr.cond (τ := SimpleType) (.bool b) (.int 1)
    (.int 2) int) {{ o, ⌜o = DartLang.Outcome.normal (.int (if b then 1 else 2))⌝ }} := by
  iintro
  wp_pures
  cases b <;> wp_pures <;> ipureintro <;> trivial

/--
`0; v!`, for a value `v` that isn't known but isn't the null object (`hv`): `wp_pures` stops at the
null check, whose step is then taken with `hv`.
-/
example (v : DartLang.Value (τ := SimpleType)) (hv : v ≠ .null) :
    ⊢@{IProp GF} WP (LoweredExpr.seq (τ := SimpleType) (.int 0) (.nullCheck (.val v)))
      {{ o, ⌜o = DartLang.Outcome.normal v⌝ }} := by
  iintro
  wp_pures
  refine DartSemantics.tac_wp_pure rfl (fun _ => DartSemantics.HeadStep.nullCheck hv) ?_
  inext
  wp_pures
  ipureintro
  trivial

/--
A block whose rest `ms` isn't known: `wp_pures` runs its first element, and stops at the rest.
-/
example (ms : List LoweredExpr)
    (Φ : DartLang.Outcome (τ := SimpleType) → IProp GF) :
    WP (LoweredExpr.block ms) {{ Φ }} ⊢ WP (LoweredExpr.block (.int 1 :: ms)) {{ Φ }} := by
  iintro H
  wp_pures
  iexact H

/--
`0; assert(true);`, when it isn't known whether assertions are checked: `wp_pures` stops at the
assertion, and takes its step once that's known.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.seq (τ := SimpleType) (.int 0) (.assert (.bool true) none))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_pures
  cases h : P.assertsEnabled <;> wp_pures <;> ipureintro <;> trivial

/-- `wp_value`, `wp_pure` and `wp_bind` each take one step: here, of `return 1;`. -/
example : ⊢@{IProp GF} WP (LoweredExpr.ret (τ := SimpleType) (.int 1))
    {{ o, ⌜o = DartLang.Outcome.returning (.int 1)⌝ }} := by
  iintro
  wp_bind
  wp_pure
  wp_value
  wp_pure
  wp_value
  ipureintro
  trivial

/--
`dart_wp_enter` steps into the body of a running call, constructor or labeled statement, here
`L: { ctorFrame(frame(return 1;)) }`, one at a time.
-/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled (τ := SimpleType) "L"
    (.ctorFrame (.frame (.ret (.int 1)) int)))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  dart_wp_enter
  dart_wp_enter
  dart_wp_enter
  wp_pures
  ipureintro
  trivial

/--
`dart_wp_enter` also steps into a body `m` that isn't known (which `wp_pures` doesn't): the goal
becomes that `m` satisfies the postcondition that the call's postcondition `Φ` holds of the call's
outcome, one step later (`framePost`).
-/
example (m : LoweredExpr) (Φ : DartLang.Outcome (τ := SimpleType) → IProp GF) :
    WP m {{ o, DartSemantics.framePost Φ o }} ⊢ WP (LoweredExpr.frame m int) {{ Φ }} := by
  iintro H
  dart_wp_enter
  iexact H

/--
`wp_bind` binds over the body of a running call, constructor or labeled statement (where
`wp_pures` would step into it).
-/
example : ⊢@{IProp GF} WP (LoweredExpr.labeled (τ := SimpleType) "L"
    (.ctorFrame (.frame (.ret (.int 1)) int)))
    {{ o, ⌜o = DartLang.Outcome.normal .null⌝ }} := by
  iintro
  wp_bind
  wp_bind
  wp_bind
  wp_pures
  ipureintro
  trivial

end DartSemantics.Tests.Specs

namespace DartSemantics.Tests.Specs.Generic

open DartLang Iris Iris.BI Iris.ProgramLogic

variable {τ : Type} [DartRuntimeTypeRepr τ]
variable {hlc : HasLC} {GF : BundledGFunctors} [DartGS τ hlc GF] [SemanticParams τ]

include hlc

/--
Reading a variable of static type `T` whose value has dynamic type `S`, for an arbitrary type
representation, where `decide` can't prove `S ≤ T`: `wp_load` leaves that goal for afterwards.
-/
example (x : DartLang.Variable (τ := τ)) (S T : τ) (hST : S ≤ T) (ℓ : Loc)
    (v : DartLang.Value (τ := τ)) :
    {{ ℓ ↦ (.val v : DartSemantics.Cell (τ := τ)) ∗ HasDynamicType v S }}
      (LoweredExpr.varAt x T ℓ)
    {{ RET .normal v; ℓ ↦ (.val v : DartSemantics.Cell (τ := τ)) }} := by
  iintro %Φ ⟨Hl, #Hty⟩ HΦ
  wp_load Hl
  · iapply HΦ
    iexact Hl
  · exact hST

end DartSemantics.Tests.Specs.Generic

namespace DartSemantics.Tests.Specs.Concrete

/-!
A concrete choice of `SemanticParams`, whose assertions are checked: whether they are is then
computed by `rfl`, with no hypothesis needed.
-/

open DartLang SimpleType Iris Iris.BI Iris.ProgramLogic

/--
A program with no declarations, whose assertions are checked. (`@[instance_reducible]` lets Lean
unfold it when it's used as an instance, as it would an `instance` declaration.)
-/
@[instance_reducible]
def assertsOn : SemanticParams SimpleType :=
  ⟨.verify, fun _ => none, fun _ => none, fun _ => none, fun _ => none, fun _ => .checked, true⟩

attribute [local instance] assertsOn

variable {hlc : HasLC} {GF : BundledGFunctors} [DartGS SimpleType hlc GF]

include hlc

/-- With `assertsOn`, `{ assert(true); assert(false); }` throws. -/
example : ⊢@{IProp GF} WP (LoweredExpr.block (τ := SimpleType)
    [.assert (.bool true) none, .assert (.bool false) none])
    {{ o, ⌜o = DartLang.Outcome.throwing (.error .assertionFailed)⌝ }} := by
  iintro
  wp_pures
  ipureintro
  trivial

end DartSemantics.Tests.Specs.Concrete
