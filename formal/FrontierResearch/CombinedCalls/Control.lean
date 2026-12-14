import FrontierResearch.AllPredicates.Control

namespace F17.Layered.CombinedCalls
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Tm

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/- In ΓD the indices for D, Z, B, A are 0, 1, 2, 3.
   appInput p y h denotes (p[Z] y)[A] h. -/
def appInput (p y h : Tm) :=
  app (inst (app (inst p (.var 1)) y) (.var 3)) h

-- Under y : Z and x : D, followed by ΓD. Neither field uses n.
def combine :=
  let first := Tm.gen (Tm.lam a (var 2))
  let second := Tm.lam (FiniteSpecialisation.Joint.K a)
    (app (var 4) (appInput (var 13) (var 1) (var 12)))
  Tm.lam a (Tm.lam (.var 1) (app (var 4) (app (app (var 2) first) second)))

def atD := app (inst (var 4) a)
  (Tm.lam (Q a) (app (var 2) (appInput (var 11) (var 4) (var 10))))
def atZ := app (inst (var 4) (.var 1)) (Tm.lam (Q (.var 1)) (var 4))
def body := app (app combine atD) atZ

/-- Both calls occur under l' after contracting the two applications. -/
def expanded :=
  let first := Tm.gen (Tm.lam a ((atD.liftTy 0).liftAt 0))
  let second := Tm.lam (FiniteSpecialisation.Joint.K a)
    (app (var 2) (appInput (var 11) (atZ.liftAt 0) (var 10)))
  app (var 2) (app (app (var 0) first) second)

theorem twoCalls :
    Has 4 ΓD combine (.arr a (.arr (.var 1) (.var 3))) ∧
    Has 4 ΓD atD a ∧ Has 4 ΓD atZ (.var 1) ∧
    Has 4 ΓD body (.var 3) ∧ Has 4 ΓD expanded (.var 3) ∧ Conv body expanded := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_⟩
  exact (FiniteSpecialisation.Check.norm 8 body).property

def query := pack (.var 2) body
def ask := Tm.gen (Tm.lam a (app (var 4) (app (var 6) query)))
def view := Tm.lam N (app (app (var 2) ask) Live.direct)
def make := Probes.shell view
def recover := app FiniteSpecialisation.Joint.decode (app make (var 0))
def iterate := app foldI (app make (var 0))

theorem controls :
    Has 0 [] make (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs ∧ Has 0 [] Probes.control (RType N) := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_,Probes.inhabited⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

end F17.Layered.CombinedCalls
