import FrontierResearch.LocalCharges.Shift

/-! With a remaining co-demand every forward shift works.
Without one the shift is exact, in both directions. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}


def turn (d p : Bool) : Bool := if d then !p else p

theorem reversed (d p) : turn d (!p) = !(turn d p) := by cases d <;> rfl

def can (d : Bool) (c : Int) (w : Bag Nat) (b : Ty) (z : Node) (h : Node → Int) :=
  if d then w = 0 ∧ c = -(localBill b z h) else w = 0 → c = localBill b z h

theorem shiftHere (d : Bool) (a : can d c w b z h) (n : clear w) (g : clean b z) (σ) :
    shifted (turn d false) c (interp free (.all b) σ (forest.ty.code (single 1+w) z))
      (interp (menu h) (.all b) σ (forest.ty.code (single 3+w) z)) := by
  have m : forest.ty.arg (forest.ty.code (single 1+w) z) ≠ 0 := by
    rw [forest.ty.left]
    exact fun v => ExactResources.singleNe _ (ExactResources.sumZero v).1
  apply rewriteShift (atFree m) (atNew _ n)
  rw [forest.ty.right]
  cases d
  · intro i k e
    rw [show c = localBill b z h from a e]
    exact (translate g h _ i).mp k
  intro i k
  apply (translate g h _ _).mpr
  rw [show c = -localBill b z h from a.2,show i + -localBill b z h + localBill b z h = i by omega]
  exact k a.1

theorem shiftAt (d : Bool) (q : Place b w z p t x y r)
    (m : clean t x) (a : can d c w b z h) (σ) :
    shifted (turn d p) c (interp free t σ x) (interp (menu h) t σ y) := by
  induction q generalizing σ with
  | here =>
    rw [clean,forest.ty.left,forest.ty.right] at m
    exact shiftHere d a (MarkerChanges.fitLabel.mp m.1).2 m.2 σ
  | poly _ _ i =>
    rw [clean,forest.ty.left,forest.ty.right] at m
    exact liftPoly m.1 (i m.2)
  | right _ _ i =>
    rw [clean,forest.tm.left,forest.tm.right] at m
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact onResult (bagSame (fun _ v => same ((fitsMembers _ _).mp m.1 _ v) h σ)) (i m.2 σ)
  | left _ _ _ i =>
    rw [clean,forest.tm.left,forest.tm.right,MarkerChanges.consFits] at m
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    have g := i m.1.1 σ
    rw [reversed] at g
    exact onDomain (same m.2 h σ)
      (bagShift (fun _ v => same ((fitsMembers _ _).mp m.1.2 _ v) h σ) g)

theorem forwards (q : Place b w z true t x y r)
    (m : clean t x) (a : w = 0 → c = localBill b z h) (i) :
    test (menu h) t y i → test free t x (i+c) :=
  shiftAt false q m a (empty _ _) i

theorem backwards (q : Place b 0 z true t x y r)
    (m : clean t x) (h : Node → Int) (i) :
    test free t x i → test (menu h) t y (i + -(localBill b z h)) :=
  shiftAt true q m (c:= -localBill b z h) (h:=h) ⟨rfl,rfl⟩ (empty _ _) i

end F17.LocalCharges
