module
public import DartLang.Lowered
public meta import Lean.PrettyPrinter.Delaborator.Builtins
public meta import Lean.Elab.Command

/-!
# Printing constructors in leading-dot form

When Lean displays a term, for example in a goal in the InfoView, a constructor application such as
`LoweredExpr.block [LoweredExpr.val (Value.int 0), LoweredExpr.val Value.null]` is shown with each
constructor's full name. Where the type is known from context, Lean accepts the shorter
*leading-dot* form `.block [.val (.int 0), .val .null]` as input, and that is how the code in this
project writes such terms. (Where a file has a `local notation "LoweredExpr" => …`, the full names
are even noisier: the notation makes `LoweredExpr` a token, so Lean quotes it as `«LoweredExpr»`.)

This file makes Lean display the constructors of the types that terms of the semantics are built
from in leading-dot form too, so that goals read like the code. The command `pp_dot_ctors T₁ T₂ …`
does this for each constructor of the inductive types `Tᵢ`; it's applied below to the inductive
types in `DartLang.Lowered`, and in `DartSemantics.State` to `Cell`. Setting the option
`dart.pp.dotCtors` to `false` (`set_option dart.pp.dotCtors false`) turns this off, so that full
names are displayed again; so does `set_option pp.all true`.

Lean displays an application of a function `N.f` whose first explicit argument `m` has type `N` in
*field notation*, as `m.f …` (for example, `m₁.seq m₂` for `LoweredExpr.seq m₁ m₂`). It doesn't
for a function whose argument of type `N` comes later, such as
`LoweredExpr.withIntMode (mode : IntMode) : LoweredExpr → LoweredExpr`; Lean does accept
`m.withIntMode mode` as input for it, though, using `m` as the first explicit argument of type
`LoweredExpr`. The command `pp_receiver_notation f₁ f₂ …` makes Lean display applications of the
functions `fᵢ` in field notation that way too. It's applied below to the functions in `DartLang`
whose receiver isn't their first explicit argument, and in `DartSemantics.Resolve` to `resolve` and
`bindVariables`. Like Lean's own field notation, it's turned off by
`set_option pp.fieldNotation.generalized false` (or `pp.fieldNotation false`, or `pp.explicit
true`).

## How it works

Lean's pretty printer first turns an `Expr` (the internal representation of a term) into `Syntax`
(a parse tree), and then formats that as text. The first stage is called *delaboration*, the
inverse of elaboration. A *delaborator* is a function that does this for some kind of `Expr`; the
`delab` attribute registers one, keyed by what it handles, and Lean tries the delaborators for an
expression's key before its default one. For an application `f a₁ … aₙ` of a constant `f`, the key
is `app.f`.

`delabDotCtor` is registered (by `pp_dot_ctors`) for each constructor `c` of the given types. It
runs Lean's default delaborator for applications (`delabApp`), which produces `T.c a₁ … aₙ`
(omitting implicit arguments such as the type representation `τ`), and replaces the head `T.c` with
`.c`. It does this only when the constructor is applied to all its arguments: a partial
application such as `LoweredExpr.seq m` is a function, and `.seq m` would only be accepted as input
where a `LoweredExpr` is expected, so it's left in full. It also leaves the result alone if the
default delaborator produced something other than a plain application of the constructor's name:
for example, Lean's field notation `m₁.seq m₂` for `LoweredExpr.seq m₁ m₂` (see the option
`pp.fieldNotation`), or `@T.c τ …` with `set_option pp.explicit true`, which shows implicit
arguments.

`delabReceiver` is registered (by `pp_receiver_notation`) for each given function `N.f`. It finds
the receiver as Lean's elaborator would, and builds `m.f a₁ … aₙ` from the other explicit arguments.
In field notation, a receiver displayed as a bare `.c` (a constructor without fields) is put in
parentheses, `(.null).f`: Lean would read `.null.f` as a single name. `delabReceiver` does this for
its own receivers, `delabDotCtor` for constructors displayed in Lean's field notation (such as
`(.null).ret`), and `delabParenDotReceiver` for other functions displayed in Lean's field notation
(such as `(.uninit).isVar`).

A delaborator that fails makes Lean try the next one, which delaborates the same expression again.
So each of these delaborators only fails before it starts delaborating the expression's arguments:
otherwise, the arguments would be delaborated twice at every level of a nested term, taking time
exponential in its depth.

All the code here is `meta`: under Lean's module system, code that runs at compile time (such as a
delaborator or a command) is marked `meta`, and its imports are `meta import`s.
-/

public meta section

namespace DartLang.PrettyPrint

open Lean Elab Command Meta PrettyPrinter Delaborator SubExpr

/--
The option `dart.pp.dotCtors`: whether to display the constructors of the types that
`pp_dot_ctors` was applied to in leading-dot form (`.c a₁ … aₙ`, rather than `T.c a₁ … aₙ`).
-/
register_option dart.pp.dotCtors : Bool := {
  defValue := true
  descr := "(pretty printer) display constructors of the Dart semantics' types in leading-dot \
    form, such as `.val (.int 0)` rather than `LoweredExpr.val (Value.int 0)`"
}

/--
Whether the option `dart.pp.dotCtors` is on, in options `o`. If it isn't set, it's on unless
`pp.all` is.
-/
def getPPDotCtors (o : Options) : Bool :=
  o.get dart.pp.dotCtors.name (!getPPAll o)

/--
Parenthesize the receiver `r` of field notation if it's in leading-dot form: `(.null).f` rather
than `.null.f`, which Lean would read as the single name `.null.f`. (A receiver with arguments, such
as `(.val .null).f`, is parenthesized anyway.)
-/
def parenDotIdent (r : Term) : DelabM Term :=
  if r.raw.isOfKind ``Parser.Term.dotIdent then `(($r)) else pure r

/--
If `stx` is in field notation (`r.f` or `r.f a₁ … aₙ`) with a receiver `r` in leading-dot form,
parenthesize the receiver (see `parenDotIdent`); otherwise, return `stx` unchanged.
-/
def parenDotReceiver (stx : Term) : DelabM Term := do
  -- The patterns are syntax quotations: `($r.$f:ident) matches field notation without arguments,
  -- and `($r.$f:ident $args*) field notation applied to arguments.
  match stx with
  | `($r.$f:ident) => `($(← parenDotIdent r).$f:ident)
  | `($r.$f:ident $args*) => `($(← parenDotIdent r).$f:ident $args*)
  | _ => return stx

/--
The delaborator that displays an application of a constructor `T.c` to all its arguments as
`.c a₁ … aₙ`, when the option `dart.pp.dotCtors` is on. Otherwise it fails, which tells Lean to
use its default delaborator instead.

It only fails before running `delabApp` (which delaborates the arguments), never after: if it
failed after, Lean would delaborate the arguments again with its default delaborator, and so on at
every level of a nested term, taking time exponential in the term's depth.
-/
def delabDotCtor : Delab :=
  whenPPOption getPPDotCtors do
    -- The expression being displayed, `T.c a₁ … aₙ`. (`failure` gives up, so that Lean falls back
    -- to its default delaborator.)
    let e ← getExpr
    let .const c _ := e.getAppFn | failure
    let .ctorInfo info ← getConstInfo c | failure
    -- Only a full application: all the type's parameters (such as `τ`), and all the constructor's
    -- own arguments.
    unless e.getAppNumArgs == info.numParams + info.numFields do failure
    let stx ← delabApp
    -- `.c`, keeping the position information of the head `T.c`, which links the printed name to
    -- the constructor (for example, for hovering over it in the InfoView).
    let dot (fn : Syntax) : Term :=
      ⟨mkNode ``Parser.Term.dotIdent
        #[mkAtomFrom fn ".", mkIdentFrom fn (.mkSimple c.lastComponentAsString)]⟩
    -- `($fn:ident) matches a name on its own (a constructor without arguments), and
    -- `($fn:ident $_*) a name applied to arguments. Anything else (such as field notation,
    -- `m₁.seq m₂`) is kept, with its receiver parenthesized if it's in leading-dot form.
    match stx with
    | `($fn:ident) => return dot fn
    | `($fn:ident $_*) => return ⟨stx.raw.setArg 0 (dot fn)⟩
    | _ => parenDotReceiver stx

/--
`pp_dot_ctors T₁ T₂ …` makes Lean display each constructor of the inductive types `Tᵢ` in
leading-dot form, by registering `delabDotCtor` as the delaborator for applications of it: for each
constructor `T.c`, it runs the command `attribute [delab app.T.c] delabDotCtor`.
-/
syntax (name := ppDotCtors) "pp_dot_ctors" (ppSpace ident)+ : command

@[inherit_doc ppDotCtors, command_elab ppDotCtors]
def elabPPDotCtors : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let T ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let .inductInfo info ← getConstInfo T
      | throwErrorAt id "pp_dot_ctors: {T} isn't an inductive type"
    for c in info.ctors do
      elabCommand (← `(attribute [delab $(mkIdent (`app ++ c))] DartLang.PrettyPrint.delabDotCtor))

/--
Whether `a` is a constructor of the inductive type `T` without fields (such as `Value.null`, for
`T = Value`), applied to its parameters, that `pp_dot_ctors` registered `delabDotCtor` for (so that
it's displayed as a bare `.c`).
-/
def isDotFieldlessCtorOf (T : Name) (a : Expr) : CoreM Bool := do
  let .const c _ := a.getAppFn | return false
  unless c.getPrefix == T do return false
  let some (.ctorInfo info) := (← getEnv).find? c | return false
  unless info.numFields == 0 && a.getAppNumArgs == info.numParams do return false
  return (delabAttribute.getEntries (← getEnv) (`app ++ c)).any
    (·.declName == ``delabDotCtor)

/--
The delaborator that parenthesizes a receiver in leading-dot form in Lean's own field notation:
`(.uninit).isVar` rather than `.uninit.isVar` for `Cell.isVar Cell.uninit` (see
`parenDotReceiver`).

Lean only displays an application of a function `T.f` in field notation with a receiver of type
`T`, so a bare `.c` receiver is a constructor of `T` without fields. This delaborator is registered
for every application (`app`), since the functions that might get such a receiver are defined
throughout the project. It gives up (fails) straight away, before delaborating anything, unless
the application's head is a function `T.f` and one of the arguments is a constructor of `T` without
fields that `delabDotCtor` displays as `.c`. Once it has run `delabApp`, it doesn't fail (see
`delabDotCtor`). (The applications of constructors themselves are handled by `delabDotCtor`,
which Lean tries first.)
-/
@[delab app]
def delabParenDotReceiver : Delab :=
  whenPPOption getPPDotCtors do
    let e ← getExpr
    let .const f _ := e.getAppFn | failure
    unless ← e.getAppArgs.anyM fun a => isDotFieldlessCtorOf f.getPrefix a do failure
    parenDotReceiver (← delabApp)

/--
The delaborator that displays a full application `N.f a₁ … m … aₙ` of a function `N.f` in field
notation, as `m.f a₁ … aₙ`, where `m` is the first explicit argument whose type is (an application
of) `N`, when Lean's options for field notation (`pp.fieldNotation` and
`pp.fieldNotation.generalized`) are on and `pp.explicit` is off. Otherwise it fails, which tells
Lean to use its default delaborator instead.
-/
def delabReceiver : Delab :=
  whenPPOption getPPFieldNotation <| whenPPOption getPPFieldNotationGeneralized <|
  whenNotPPOption getPPExplicit do
    let e ← getExpr
    let .const f _ := e.getAppFn | failure
    let args := e.getAppArgs
    let info ← getConstInfo f
    -- The receiver's position among the arguments, and the positions of the explicit arguments.
    -- `forallTelescope` introduces a local variable for each of `f`'s parameters, so that their
    -- binder information (explicit or not) and types can be inspected.
    let some (recv, explicit) ← forallTelescope info.type fun xs _ => do
        -- Only a full application.
        if xs.size != args.size then return none
        let mut recv : Option Nat := none
        let mut explicit : Array Nat := #[]
        for i in [0:xs.size] do
          let x := xs[i]!
          if (← x.fvarId!.getBinderInfo).isExplicit then
            explicit := explicit.push i
            if recv.isNone && (← inferType x).getAppFn.constName? == some f.getPrefix then
              recv := some i
        return recv.map (·, explicit)
      | failure
    -- Delaborate the receiver and the other explicit arguments. `withNaryArg i` focuses on
    -- argument `i`, so that position information links the printed argument to it.
    let r ← parenDotIdent (← withNaryArg recv delab)
    let rest ← (explicit.filter (· != recv)).mapM fun i => withNaryArg i delab
    -- The field name `f`, linked to the function (for example, for hovering over it).
    let field : Ident :=
      ⟨(← withNaryFn <| annotateTermInfo (mkIdent (.mkSimple f.lastComponentAsString))).raw⟩
    if rest.isEmpty then `($r.$field:ident) else `($r.$field:ident $rest*)

/--
`pp_receiver_notation f₁ f₂ …` makes Lean display full applications of the functions `fᵢ` in field
notation, with the receiver taken from the first explicit argument whose type is the function's
namespace (`N.f a m` as `m.f a`, when `m : N`), by registering `delabReceiver` as the delaborator
for applications of each `fᵢ`. That is the argument that Lean's elaborator would use for `m.f a`
in input, so the result reads back as the same term.
-/
syntax (name := ppReceiverNotation) "pp_receiver_notation" (ppSpace ident)+ : command

@[inherit_doc ppReceiverNotation, command_elab ppReceiverNotation]
def elabPPReceiverNotation : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    elabCommand (← `(attribute [delab $(mkIdent (`app ++ f))] DartLang.PrettyPrint.delabReceiver))

end DartLang.PrettyPrint

end

pp_dot_ctors DartLang.LoweredExpr DartLang.Value DartLang.EctxItem DartLang.Outcome
  DartLang.ConstValue DartLang.DynamicError DartLang.CheckKind DartLang.IntBinOp DartLang.IntMode
  DartLang.Member

/-
The functions in `DartLang` whose receiver of their namespace's type isn't their first explicit
argument. Those whose receiver would be a list, such as `LoweredExpr.withIntModeList (mode) (ms :
List LoweredExpr)`, are left out: Lean would look up `ms.withIntModeList` in the namespace `List`.
-/
pp_receiver_notation DartLang.LoweredExpr.withIntMode DartLang.LoweredExpr.withSuperclass
  DartLang.EctxItem.handlesBreak
