import FrontierResearch.MarkerChanges.Prices

/-! A type-visible change reaches the actual label bag of
a universal. A change inside an opaque variable has zero effect. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

inductive Visible (i j : Nat) : Bool → Ty → Node → Node → Prop where
  | here (b l z) : Visible i j false (.all b)
      (forest.ty.code (single i+l) z) (forest.ty.code (single j+l) z)
  | poly {p u v b : _} (l) : Visible i j p b u v →
      Visible i j p (.all b) (forest.ty.code l u) (forest.ty.code l v)
  | left {p u v a b : _} (k z) : Visible i j (!p) a u v →
      Visible i j p (.arr a b) (forest.tm.code (single u+k) z) (forest.tm.code (single v+k) z)
  | right {p u v a b : _} (k) : Visible i j p b u v →
      Visible i j p (.arr a b) (forest.tm.code k u) (forest.tm.code k v)

theorem rawChange (h : Visible i j p t u v) : Change i j p u v := by
  induction h with
  | here => exact .here _ _
  | poly _ _ ih => exact .poly _ ih
  | left _ _ _ ih => exact .left _ _ ih
  | right _ _ ih => exact .right _ ih

def sign (p : Bool) : Int := if p then 1 else -1

theorem signFlip (p) : sign (!p) = -sign p := by cases p <;> rfl

theorem pays (r : i ≠ j) (h : Visible i j p t u v) :
    grade j t v = grade j t u + sign p := by
  induction h with
  | here =>
    rw [gradePoly,gradePoly,forest.ty.left,forest.ty.left,forest.ty.right,
      forest.ty.right,weightSum,weightSum,weightOne,weightOne]
    change _ - ((if j = j then 1 else 0) + _) = _ - ((if i = j then 1 else 0) + _) + (-1 : Int)
    rw [if_pos rfl,if_neg r]
    omega
  | poly _ _ ih =>
    rw [gradePoly,gradePoly,forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right,ih]
    omega
  | left _ _ _ ih =>
    rw [gradeArrow,gradeArrow,forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right,
      score,weightSum,weightSum,weightOne,weightOne,ih,signFlip]
    omega
  | right _ _ ih =>
    rw [gradeArrow,gradeArrow,forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right,ih]
    omega

theorem visible (h : Change i j p u v) (d : grade j t u ≠ grade j t v) :
    Visible i j p t u v := by
  induction t generalizing p u v with
  | var => exact False.elim (d rfl)
  | arr a b ih jh =>
    rw [gradeArrow,gradeArrow] at d
    have a := termView h
    rw [← forest.tm.eta u,← forest.tm.eta v]
    rcases a with ⟨k,e⟩|⟨⟨x,y,l,q,r,w⟩,c⟩
    · rw [k] at d ⊢
      exact .right _ (jh e (fun n => d (by rw [n])))
    rw [r,w,c] at d ⊢
    rw [score,weightSum,weightSum,weightOne,weightOne] at d
    exact .left _ _ (ih q (fun n => d (by rw [n])))
  | all b ih =>
    rw [gradePoly,gradePoly] at d
    have a := typeView h
    rw [← forest.ty.eta u,← forest.ty.eta v]
    rcases a with ⟨k,e⟩|⟨⟨x,y,l,⟨s,rfl,rfl⟩,r,w⟩,c⟩
    · rw [k] at d ⊢
      exact .poly _ (ih e (fun n => d (by rw [n])))
    rw [r,w,c]
    cases p
    · exact .here _ _ _
    contradiction

theorem bagVisible (h : many (Change i j) p k l) (d : score j t k ≠ score j t l) :
    many (fun p => Visible i j p t) p k l := by
  obtain ⟨x,y,w,q,rfl,rfl⟩ := h
  rw [score,weightSum,weightSum,weightOne,weightOne] at d
  exact ⟨_,_,_,visible q (fun e => d (by rw [e])),rfl,rfl⟩

theorem bagPays (r : i ≠ j) (h : many (fun p => Visible i j p t) p k l) :
    score j t l = score j t k + sign p := by
  obtain ⟨x,y,w,q,rfl,rfl⟩ := h
  rw [score,weightSum,weightSum,weightOne,weightOne,pays r q];omega

theorem noIncrease (r : i ≠ j) (h : many (Change i j) false k l) (t) :
    score j t l ≤ score j t k := by
  by_cases d : score j t k = score j t l
  · rw [d];exact Int.le_refl _
  have q := bagPays r (bagVisible h d)
  rw [show sign false = -1 from rfl] at q
  omega

end F17.MarkerChanges
