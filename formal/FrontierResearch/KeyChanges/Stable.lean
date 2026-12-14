import FrontierResearch.KeyChanges.Read

/-! Detect the governing label bag by any menu separating
the two endpoints. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open ChargedTests (Menu freeRates market)
variable {M : Menu forest Int} {σ : Env Node Int}


def Stable (M : Menu forest Int) (w : Bag Nat) (x y : Node) :=
  ∀ L P, M.permits L P → ∀ i, supply L w i → ∀ j, P x j ↔ P y j

def Agrees (w : Bag Nat) (x y : Node) (α : Nat → Bag Nat) (σ : Env Node Int) :=
  ∀ i, α i = w → ∀ j, σ i x j ↔ σ i y j

theorem same (a : End x y w p α t u v r) (k : Stable M w x y)
    (g : Agrees w x y α σ) (j : Int) :
    interp M t σ u j ↔ interp M t σ v j := by
  induction a generalizing σ j with
  | here e _ => exact g _ e _
  | left _ _ _ i =>
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact forall_congr' fun _ => imp_congr_left (MarkerChanges.factor _ (i g) _ _)
  | right _ _ i =>
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact forall_congr' fun _ => imp_congr_right fun _ => i g _
  | poly l _ i =>
    simp only [interp]
    rw [forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right]
    refine forall_congr' fun L => forall_congr' fun P => imp_congr_right fun h =>
      forall_congr' fun a => imp_congr_right fun s => i ?_ _
    rintro (_|n) e
    · have : l = w := e
      subst l;exact k L P h a s
    exact g n e

theorem nonempty (a : End x y w p α t u v r) : w ≠ 0 := by
  induction a with
  | here _ n => exact n
  | left _ _ _ i => exact i
  | right _ _ i => exact i
  | poly _ _ i => exact i

theorem agree (a : End x y w p blank t u v r) (k : Stable M w x y) (i) :
    test M t u i ↔ test M t v i :=
  same a k (fun _ l => False.elim (nonempty a l.symm)) i

theorem unchanged (a : End x y w p blank t u v r) (i) :
    test free t u i ↔ test free t v i := by
  apply agree a
  rintro L P (rfl|⟨rfl,rfl⟩) j h
  · exact False.elim (ChargedTests.noEmpty _ (nonempty a) _ h)
  exact fun _ => Iff.rfl

def unit (x : Node) (y : Node) : Int := if x = y then 1 else 0

theorem apart {i j : Nat} (h : i ≠ j) (g : Change i j p x y) : x ≠ y := by
  intro e
  have u := MarkerChanges.consumes h g
  rw [e] at u
  omega

theorem identified (g : Change 1 3 p x y) (c : Change 1 3 false u v) {s : Bool}
    (m : ∀ h : Node → Int, (if s then h x - h y else h y - h x) = h u - h v) :
    s = true ∧ x = u ∧ y = v := by
  have a := apart (by decide) g
  have b := apart (by decide) c
  have h := m (unit u)
  have j := m (unit v)
  simp only [unit,if_neg b,if_neg b.symm] at h j
  cases s
  · have l : u = y := by split at h <;> split at h <;> simp_all <;> omega
    have k : v = x := by split at j <;> split at j <;> simp_all <;> omega
    have d := MarkerChanges.consumes (by decide) g
    have f := MarkerChanges.consumes (by decide) c
    subst u;subst v;omega
  exact ⟨rfl,by by_cases e : u = x <;> simp_all <;> split at h <;> omega,
    by by_cases e : v = y <;> simp_all <;> split at j <;> omega⟩

end F17.KeyChanges
