import FrontierResearch.SharedIteration.Quantified

/-! The same outer reader, but h can query the child at its own type.
The iterator still selects the other branch of l. -/
namespace F17.FiniteSpecialisation.Joint.OpenQueries
open Tm

-- Under q,l',b,a,z,n,k,l,g,f,h,p. Type variables D,Z,B,A.
def reply := lam (Q a) (app (var 2) (app (inst (var 5) (.var 3)) (var 10)))
-- Under z,n,k,l,g,f,h,p. Package with three more term binders.
def query := pack (.var 2) (app (var 2) (app (inst (var 4) a) reply))
def ask := gen (lam a (app (var 4) (app (var 6) query)))
-- Under n,k,l,g,f,h,p and B,A.
def direct := lam (K a) (app (var 4) (app (inst (var 1) (.var 1)) (var 6)))
def view := lam N (app (app (var 2) ask) direct)
def ctor := Probes.shell view

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def read := app decode (app ctor (var 0))
def fold := app foldI (app ctor (var 0))
theorem typed : Has 0 [] ctor (.arr (P N) N) := Check.sound rfl
theorem openTypes : Has 0 [P N] read (P N) ∧ Has 1 [P N,K a] fold a ∧
    Has 1 [P N,K a] rhs a := ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩
theorem recover : Conv read (var 0) := by
  apply Conv.trans _ ((expandN (var 0)).property)
  exact (Check.norm 40 read).property
theorem iterate : Conv fold rhs := by
  apply Conv.trans (Check.norm 40 fold).property
  exact (Check.norm 40 rhs).property.symm

end F17.FiniteSpecialisation.Joint.OpenQueries
