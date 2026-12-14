import FrontierResearch.SimultaneousRetractions.Challenge
import FrontierResearch.ContinuumRequests.Handler

/-! The constant recursive input isolates a possible retraction.
Only one instantiation of the transported handler is observed. -/
namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap absD bot cb cp closedAbs closedAp eval constFin finAp)
open Tags.Boundary (finId)
open Diagonal (code vv validVV)
open FiniteSpecialisation (a)

def run (k : Row) (X) (t r p : Row) :=
  act (act (act (act k (diag (code X))) t) r) p

def take (k f y : D) :=
  ap (ap (ap (ap k (code vv)) bot) (absD fun _ => ap f y)) bot
def insert (k f : Row) : Row := fun j => absD (take (k j) (f j))

theorem takeFin (k f) : Tags.Fin (take k f) :=
  finAp (finAp (constFin _) (show Tags.Fin (fun y => absD fun _ => ap f y) from
    fun x t => finAp (constFin _) finId x (cod t))) (constFin _)

theorem insertGood {k f} (v : good k) : good (insert k f) :=
  fun j => closedAbs (takeFin _ _) fun _ _ =>
    closedAp (closedAp (closedAp (closedAp (v j) _) _) _) _

theorem insertAt (k f) {y} (g : good y) :
    act (insert k f) y = run k vv (diag bot) (constant (act f y)) (diag bot) :=
  funext fun j => eval (takeFin _ _) (g j)

def legalK (A : Can) (k : Row) :=
  holds W (K a) (extendAt 0 A initial) k

theorem into {A B : Can} {k f} (v : legalK A k) (cf : good f) (h : maps B A f) :
    maps B A (insert k f) := by
  intro y cy hy
  rw [insertAt _ _ cy]
  apply v vv validVV top ((available chosen).1 _) _ goodBot (basic _ _ _) _
    (goodConst (show good (act f y) from fun j => closedAp (cf j) _)) _ _ goodBot (basic _ _ _)
  intro x cx _
  rw [value _ cx]
  exact h _ cy hy

def transportTest (k f g t : Row) := ∀ y, good y →
    run t vv (diag bot) (constant y) (diag bot) = act g (act (insert k f) y)

theorem retract {A : Can} {i k f g} (ck : good k) (v : legalK A k)
    (cf : good f) (hf : maps (B i) A f) (cg : good g) (hg : maps A (B i) g)
    (t : transportTest k f g (chosen i)) :
    through (B i) A (insert k f) g := by
  refine ⟨insertGood ck,cg,into v cf hf,hg,?_⟩
  intro x cx
  rw [← t x cx,run,chosen,runTest _ goodBot (goodConst cx) goodBot,value _ goodBot]

/-- Any transformation of the handler preserving these constant
experiments must miss the chosen handler at some index. -/
theorem missed {A : Can} {k} (ck : good k) (v : legalK A k) :
    ∃ i, ∀ f g, good f → maps (B i) A f → good g → maps A (B i) g →
      ¬ transportTest k f g (chosen i) := by
  apply Classical.byContradiction
  intro bad
  apply noCommon (B := B) (fun i => presents _ _) A
  intro i
  apply Classical.byContradiction
  intro missing
  apply bad
  exact ⟨i,fun f g cf hf cg hg t =>
    missing ⟨_,_,retract ck v cf hf cg hg t⟩⟩

end F17.SimultaneousRetractions
