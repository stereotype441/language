module
public import DartLang.Lowered
public import DartLang.PrettyPrint
public import DartSemantics.BindAttr

/-!
# Resolving variables to heap cells

Local variables live in heap cells (see `Loc`). When a local variable is declared, the semantics
allocates a cell for it and *resolves* each reference `var v T` in the variable's scope to the
run-time-only form `varAt v T ℓ`, which refers to the cell at `ℓ` directly.

Here a variable's scope is the rest of the enclosing block, after its declaration. This departs from
the language specification, where every declaration in a block is in scope throughout the block,
and it's a compile-time error to refer to a local variable before its declaration. So a program
such as `int x; { x; int x; }` is an error in Dart, but here the first inner read of `x` reads the
outer `x`. This only matters for programs that Dart rejects, which the elaborator should reject
before they get here.
-/

namespace DartLang

variable {τ : Type} [DartTypeRepr τ]

local notation "Variable" => Variable (τ := τ)
local notation "LoweredExpr" => LoweredExpr (τ := τ)

/--
Whether one of the elements `ms` of a block (not counting nested blocks) declares variable `x`,
which shadows an outer `x` for the rest of the block (see `LoweredExpr.resolveBlock`).
-/
@[expose]
public def LoweredExpr.declaresVar (x : Variable) (ms : List LoweredExpr) : Bool :=
  ms.any fun
    | .declare v _ _ => v == x
    | _ => false

mutual

/--
Resolve each reference to variable `x` in `m` to the cell at `ℓ`: replace each `var x T` that `x`
isn't shadowed for with `varAt x T ℓ`, and each assignment `variableSet x m'` with
`variableSetAt x ℓ m'`.

Values (in `val`, `throwing` and `returning`) and labels are left alone, since they contain no
variable references.
-/
@[expose]
public def LoweredExpr.resolve (x : Variable) (ℓ : Loc) : LoweredExpr → LoweredExpr
  | .var v T => if v = x then .varAt v T ℓ else .var v T
  | .nullCheck m => .nullCheck (m.resolve x ℓ)
  | .as m T => .as (m.resolve x ℓ) T
  | .is m T => .is (m.resolve x ℓ) T
  | .null => .null
  | .bool b => .bool b
  | .int n => .int n
  | .declare v T startsNull => .declare v T startsNull
  | .cond m₁ m₂ m₃ T => .cond (m₁.resolve x ℓ) (m₂.resolve x ℓ) (m₃.resolve x ℓ) T
  | .block ms => .block (LoweredExpr.resolveBlock x ℓ ms)
  | .propertyGet m p T => .propertyGet (m.resolve x ℓ) p T
  | .variableSet v m =>
    if v = x then .variableSetAt v ℓ (m.resolve x ℓ) else .variableSet v (m.resolve x ℓ)
  | .unsupported kind T => .unsupported kind T
  -- The callee's body is in the function table, not here, so only the arguments are resolved.
  | .call f args T => .call f (LoweredExpr.resolveList x ℓ args) T
  | .ret m => .ret (m.resolve x ℓ)
  | .check kind m => .check kind (m.resolve x ℓ)
  | .checkEq m₁ m₂ => .checkEq (m₁.resolve x ℓ) (m₂.resolve x ℓ)
  | .loop m => .loop (m.resolve x ℓ)
  | .labeled l m => .labeled l (m.resolve x ℓ)
  | .brk l => .brk l
  | .intBin op mode m₁ m₂ => .intBin op mode (m₁.resolve x ℓ) (m₂.resolve x ℓ)
  | .intNeg mode m => .intNeg mode (m.resolve x ℓ)
  | .primEq m₁ m₂ => .primEq (m₁.resolve x ℓ) (m₂.resolve x ℓ)
  -- As for a call, the constructor's body is in the constructor table, not here.
  | .new k args T => .new k (LoweredExpr.resolveList x ℓ args) T
  | .initCtor m k args => .initCtor (m.resolve x ℓ) k (LoweredExpr.resolveList x ℓ args)
  | .initField m name m₂ => .initField (m.resolve x ℓ) name (m₂.resolve x ℓ)
  | .propertySet m name m₂ => .propertySet (m.resolve x ℓ) name (m₂.resolve x ℓ)
  -- As for a call, the member's body is in the member table, not here.
  | .methodCall m name args T =>
    .methodCall (m.resolve x ℓ) name (LoweredExpr.resolveList x ℓ args) T
  | .superCall m name slot args T =>
    .superCall (m.resolve x ℓ) name slot (LoweredExpr.resolveList x ℓ args) T
  | .superGet m name slot T => .superGet (m.resolve x ℓ) name slot T
  | .superSet m name slot m₂ => .superSet (m.resolve x ℓ) name slot (m₂.resolve x ℓ)
  | .identical m₁ m₂ => .identical (m₁.resolve x ℓ) (m₂.resolve x ℓ)
  -- A let variable named `x` shadows the outer `x` in the body.
  | .letIn v m₁ m₂ => .letIn v (m₁.resolve x ℓ) (if v = x then m₂ else m₂.resolve x ℓ)
  | .constant c => .constant c
  | .concat parts => .concat (LoweredExpr.resolveList x ℓ parts)
  | .assert c msg =>
    .assert (c.resolve x ℓ) (match msg with | none => none | some m => some (m.resolve x ℓ))
  -- A declaration of `x` among the statements shadows the outer `x` in the value too.
  | .blockExpr ms m =>
    .blockExpr (LoweredExpr.resolveBlock x ℓ ms)
      (if LoweredExpr.declaresVar x ms then m else m.resolve x ℓ)
  | .val v => .val v
  | .throwing v => .throwing v
  | .returning v => .returning v
  | .breaking l => .breaking l
  | .frame m T => .frame (m.resolve x ℓ) T
  | .varAt v T ℓ' => .varAt v T ℓ'
  | .seq m₁ m₂ => .seq (m₁.resolve x ℓ) (m₂.resolve x ℓ)
  -- The target is already resolved, but `x` may still occur in the right-hand side.
  | .variableSetAt v ℓ' m => .variableSetAt v ℓ' (m.resolve x ℓ)
  | .ctorRun ℓ' k vs => .ctorRun ℓ' k vs
  | .ctorFrame m => .ctorFrame (m.resolve x ℓ)
  | .checkPromotion T m => .checkPromotion T (m.resolve x ℓ)
  | .assertFail msg => .assertFail (match msg with | none => none | some m => some (m.resolve x ℓ))

/--
Resolve each reference to variable `x` in the elements `ms` of a block to the cell at `ℓ`, as
`LoweredExpr.resolve` does. A declaration of `x` among the elements shadows the outer `x` for the
rest of the block, so resolution stops there.
-/
@[expose]
public def LoweredExpr.resolveBlock (x : Variable) (ℓ : Loc) :
    List LoweredExpr → List LoweredExpr
  | [] => []
  | m :: ms =>
    match m with
    | .declare v _ _ => if v = x then m :: ms else m :: resolveBlock x ℓ ms
    | _ => m.resolve x ℓ :: resolveBlock x ℓ ms

/--
Resolve each reference to variable `x` in a list of expressions (such as a call's arguments) to the
cell at `ℓ`, as `LoweredExpr.resolve` does.
-/
@[expose]
public def LoweredExpr.resolveList (x : Variable) (ℓ : Loc) :
    List LoweredExpr → List LoweredExpr
  | [] => []
  | m :: ms => m.resolve x ℓ :: resolveList x ℓ ms

end

/--
Bind free variables (such as formal parameters) to cells: resolve each variable in `bindings` to
its cell, as if it had been declared around `m`. Running an expression that has free variables
starts with binding them to cells allocated in the initial state.
-/
@[expose]
public def LoweredExpr.bindVariables (bindings : List (Variable × Loc)) (m : LoweredExpr) :
    LoweredExpr :=
  bindings.foldl (fun m (x, ℓ) => m.resolve x ℓ) m

/-
Record the equation lemmas of the binding operations, and of the operations that fill in a function
body's integer modes and `super` slots, in the simp set `dart_bind_simp`, so that they're generated
once, here, rather than in each file whose proofs compute these operations (see `BindAttr.lean`).
The list lemmas compute the `List.zip` and `List.foldl` that `bindVariables` uses.
-/
attribute [dart_bind_simp] LoweredExpr.resolve LoweredExpr.resolveList LoweredExpr.resolveBlock
  LoweredExpr.declaresVar LoweredExpr.bindVariables LoweredExpr.withIntMode
  LoweredExpr.withIntModeList LoweredExpr.withSuperclass LoweredExpr.withSuperclassList
  List.zip_cons_cons List.zip_nil_left List.zip_nil_right List.foldl_cons List.foldl_nil

end DartLang

-- Display applications of `resolve` and `bindVariables` in field notation, such as
-- `m.resolve x ℓ` (see `DartLang.PrettyPrint`).
pp_receiver_notation DartLang.LoweredExpr.resolve DartLang.LoweredExpr.bindVariables
