import FrontierResearch.ChargedTests.Chain

/-! The candidate target for Boolean simulation. A cancelling
extra demand has the opposite grade of the entire clause bag. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)

open FiniteSpecialisation.Relative (T)
open ExactResources (Grade)


def B := Ty.all (.arr (.var 0) (.arr (.arr (.var 0) (.var 1)) (.var 1)))
def U := Ty.arr B (.arr (.arr B (.var 0)) (.arr (.var 0) (.var 0)))
def V := Ty.all (.arr U (.var 0))

theorem closed : V.ok 0 := by simp [Ty.ok,V,U,B]

def pad (w : Web) (p : w.D) (c) :=
  w.tm.code 0 (w.tm.code 0 (w.tm.code (single p + c) p))
def wrapped (w : Web) (p : w.D) (c) :=
  w.ty.code 0 (w.tm.code (single (pad w p c) + c) p)

theorem spine (w : Web) (p c) : w.tm.result (w.ty.result (wrapped w p c)) = p := by
  rw [wrapped,w.ty.right,w.tm.right]

theorem wrapGrade (g : Grade w) (p c) :
    g.term (wrapped w p c) = g.term p := by
  have t l z : g.term (w.tm.code l z) = g.term z - weight g.term l := by have := g.app l z; omega
  have u l z : g.term (w.ty.code l z) = g.term z - weight g.label l := by have := g.inst l z; omega
  simp only [wrapped,pad,u,t,weightZero,weightSum,weightOne]
  omega

def plan (w : Web) (v : w.D → Int) : Plan w V := (v,standard w (.arr U (.var 0)))

noncomputable def costU (w : Web) (v : w.D → Int) :=
  bill (freeRates w) U (standard w U) (front v (zeros w))

theorem padBill (w : Web) (c p) (v : w.D → Int) :
    costU w v (pad w p c) = -weight v c := by
  simp only [costU,U,bill,pad,w.tm.left,w.tm.right,weightZero,weightSum,weightOne,
    show front v (zeros w) 0 = v from rfl]
  change v p - (v p + weight v c) - 0 - 0 = _
  omega

theorem wrapBill (w : Web) (p c) (v : w.D → Int) :
    amount (freeRates w) V (plan w v) (wrapped w p c) =
      v p - (-weight v c + weight (costU w v) c) := by
  unfold amount V plan wrapped
  simp only [bill,w.ty.left,w.ty.right,if_true,w.tm.left,w.tm.right,weightSum,weightOne]
  change v p - (costU w v (pad w p c) + weight (costU w v) c) = _
  rw [padBill]

theorem obstructed {p c} (v : w.D → Int) (h : v p = 0)
    (k : weight v c ≠ 0) (l : weight (costU w v) c = 0) :
    ¬ rigid w V (wrapped w p c) := by
  intro r
  have a := (price r (freeRates w) (plan w v) 0).mp ((r 0).mpr rfl)
  rw [wrapBill,h,l] at a
  omega


theorem sumClean {A : Type} (l : List A) {v : A → Int} (h : ∀ q ∈ l, v q = 0) :
    weight v (bag l) = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [← consB,weightSum,weightOne,h q List.mem_cons_self,ih (fun _ a => h _ (List.mem_cons_of_mem _ a))]
    rfl

noncomputable def fee (w : Web) (p : w.D) : w.D → Int := by
  classical
  exact fun x => if x = p then 0 else 1

theorem away (w : Web) (p : w.D) (l : List w.D) :
    0 ≤ weight (fee w p) (bag l) ∧
      ∀ q ∈ l, q ≠ p → 0 < weight (fee w p) (bag l) := by
  classical
  induction l with
  | nil => exact ⟨Int.le_refl _,by simp⟩
  | cons q l ih =>
    rw [← consB,weightSum,weightOne]
    have a : 0 ≤ fee w p q := by unfold fee;split <;> decide
    have b := ih.1
    refine ⟨by omega,?_⟩
    intro r k x
    rcases List.mem_cons.mp k with rfl|v
    · simp only [fee,if_neg x];omega
    have := ih.2 r v x
    omega

theorem noPad {s d e p q} (a : Embeds 0 s V e d) (h : rigid w s p)
    (l : List w.D) (v : q ∈ l) (u : q ≠ p)
    (o : ∀ b ∈ l, costU w (fee w p) b = 0) :
    ¬ trace w e d p (wrapped w p (bag l)) := by
  intro k
  exact obstructed (fee w p) (by simp [fee]) (Int.ne_of_gt ((away w p l).2 q v u))
    (sumClean l o) (forces a k h)

end F17.ChargedTests
