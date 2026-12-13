import FrontierResearch.HandlerProbes.Exclusion

/-! The new handler sends q back to the outer h. -/
namespace F17.FiniteSpecialisation.Joint.Live
open Tm

-- Under l'',v,u,q,l',b,a,z,n,k,l,g,f,h,p. Types E,D,Z,B,A.
def pre := lam a (app (var 6) (app (var 3) (var 0)))
def post := lam (.var 1) (app (var 2) (app (var 7) (var 0)))
def carry := pack (.var 3) (app (var 6) (call (var 3) a pre post (var 0)))
-- Under q,l',b,a,z,n,k,l,g,f,h,p. Types D,Z,B,A.
def reply := lam (Q a) (app (var 2) (app (var 10) carry))
def query := pack (.var 2) (app (var 2) (app (inst (var 4) a) reply))
def ask := gen (lam a (app (var 4) (app (var 6) query)))
def direct := OpenQueries.direct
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

end F17.FiniteSpecialisation.Joint.Live
