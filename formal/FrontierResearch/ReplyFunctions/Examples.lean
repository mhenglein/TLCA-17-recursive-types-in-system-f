import FrontierResearch.ReplyFunctions.Range

/-! The same pointwise reply that computed read at one test
is separated at the test for the function supplied to tab. -/
namespace F17.ReplyFunctions
open Tm Layered.Request
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- In ΓD the index of b is one. The new binder below it is q.
def first := app (var 10) Live.carry

theorem live : Factors Live.reply a (var 1) first :=
  ⟨FiniteSpecialisation.Check.ok rfl,Layered.Request.original.typed,.var rfl,
    FiniteSpecialisation.Check.sound rfl,.refl⟩

def functions := Ty.arr a a
-- The input of the last map now has type A→A. In its body the first
-- binder is this function, replacing the package at the same index.
def applyTab := ReplyRange.tab a (var 3) (var 2) (var 1) ReplyRange.dummy (var 0)
def lastMap := lam (raised functions) applyTab
def argument := lam (.var 3) (app (var 11) (pack (.var 3) ReplyRange.inside))

theorem pointwise : Factors ReplyRange.reply functions lastMap argument where
  scope := FiniteSpecialisation.Check.ok rfl
  typed := ReplyRange.replyTyped
  lastMap := FiniteSpecialisation.Check.sound rfl
  arg := FiniteSpecialisation.Check.sound rfl
  equation := .lam (Q a) (.symm (.beta (raised functions) (applyTab.liftAt 1) argument))

theorem excludes {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N ReplyRange.ctor r :=
  noRecursor (body := P a) pointwise hr

theorem originalAgain {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N Live.ctor r :=
  noRecursor (body := P a) live hr

theorem control :
    Has 0 [] Probes.control (RType N) ∧
    Conv ReplyRange.read (var 0) ∧ Conv ReplyRange.fold rhs ∧
    Tags.val ReplyRange.reply ReplyRange.tags ReplyRange.env = Layered.read ∧
    ¬ Algebra.Law N ReplyRange.ctor Probes.control :=
  ⟨Probes.inhabited,ReplyRange.equations.2.2.1,ReplyRange.equations.2.2.2,ReplyRange.equal,
    excludes Probes.inhabited⟩

/-- This reply preserves every closed constant package, even in the
bottom environment. No factorization of the required kind is possible. -/
def simple := lam (Q a) (call (var 0) a identA identA (var 1))

theorem simpleTyped : Has 4 Layered.ΓD simple (H a) :=
  FiniteSpecialisation.Check.sound rfl

open Pure.Model
open Tags (ap bot cb)
open Stream.Raw (empty)
open Layered (add name large seed)

theorem blank (T) : Layered.Good (add (name (large (labelFor T a)))
    (add (name a) (add (name a) (add (name a) seed)))) Layered.ΓD empty empty :=
  ⟨Layered.ce,Layered.ce,fun _ => ⟨0,trivial,rfl⟩,fun _ _ _ => Tags.basic _ _ _ _⟩

theorem noFactor {T e u} (h : Factors simple T e u) : False := by
  obtain ⟨z,cz,_,ne⟩ := misses h (d := a) (blank T)
  apply ne
  rw [simple,ReplyRange.arg _ _ _ _ (Layered.constClosed cz),call]
  change ap (ap (ap (ap (Layered.constant z) bot) Joins.identity) Joins.identity) bot = z
  rw [Layered.constant,Tags.eval (Tags.constFin _) cb,Tags.eval (Tags.constFin _) Joins.ci,
    Tags.eval (Tags.constFin _) Joins.ci,Tags.eval (Tags.constFin _) cb]

open Tags (absD codes closedVal)
open Tags.Boundary (finId)

-- A graph argument may report the first tag even though no
-- polymorphic System F term is required to implement that action.
def reportTag := absD ReplyRange.iter
theorem tagFin : Tags.Fin ReplyRange.iter :=
  ReplyRange.finConst (ReplyRange.finConst (ReplyRange.finConst finId))
theorem tagClosed : Closed reportTag := Tags.closedAbs tagFin fun _ => ReplyRange.ci

theorem tagRead : ap Layered.read reportTag = bot := by
  rw [Layered.read,Tags.eval Layered.outFin tagClosed,Layered.out,
    reportTag,Tags.eval tagFin cb,ReplyRange.iterAt Joins.ci Joins.ci cb]

def byTag {m f g l} (ht : Has 4 Layered.ΓD m (H a))
    (eq : Conv m (lam (Q a) (call (var 0) a f g l))) : Test m where
  typed := ht
  target := id
  fresh := Layered.notLarge
  different := by
    intro d B Z ζ s v hit e
    have p := (congrArg (fun t => ap t reportTag) e).trans tagRead
    have r := v.r.pushD tagClosed
    rw [Tags.sound eq v.g v.r,ReplyRange.arg _ _ _ _ tagClosed,call,
      Tags.val,Tags.val,Tags.val,Tags.val] at p
    change ap (ap (ap (ap reportTag (ζ 0)) _) _) _ = bot at p
    have output : ap reportTag (codes.get 1) = ReplyRange.iter (codes.get 1) :=
      Tags.eval tagFin (codes.valid 1)
    rw [hit,output,
      ReplyRange.iterAt (closedVal _ v.g r) (closedVal _ v.g r) (closedVal _ v.g r)] at p
    have yes : codes.get 1 (Tags.token 0) := Ent.refl
    rw [p] at yes
    exact yes

theorem byTagExcludes {m f g l r body} (ht : Has 4 Layered.ΓD m (H a))
    (eq : Conv m (lam (Q a) (call (var 0) a f g l)))
    (hr : Has 0 [] r (Interaction.recursion N body)) :
    ¬ Algebra.Law N (ctor m) r := noRule (byTag ht eq) hr

theorem simpleExcludes {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor simple) r :=
  byTagExcludes (f := identA) (g := identA) (l := var 1) (body := P a) simpleTyped .refl hr

end F17.ReplyFunctions
