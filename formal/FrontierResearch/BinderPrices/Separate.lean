import FrontierResearch.BinderPrices.Sites

/-! Separate one proposed local price from the finitely many
other normalized prices without leaving the integers. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

structure Profile (w : Web) where
  denomPred : Nat := 0
  val : Rates w → Int
  affine : ∀ n x y, val (mix n x y) = n * val x + val y

def scale (a : Profile w) : Int := (a.denomPred : Int) + 1

def gap (a : Profile w) (u : Site w) (g : Rates w) : Int :=
  scale a * amount w u.1 u.2 g - mass (w.ty.arg u.2) * a.val g

def matchesAt (a : Profile w) (t : Ty) (p : w.D) :=
  ∀ g, scale a * amount w t p g = mass (w.ty.arg p) * a.val g

theorem gapMix (a : Profile w) (u : Site w) (n x y) :
    gap a u (mix n x y) = n * gap a u x + gap a u y := by
  simp only [gap,mixed,a.affine,Int.mul_add,Int.mul_sub]
  rw [Int.mul_left_comm (mass _) n,Int.mul_left_comm (scale a) n]
  omega

theorem dominates {n i j : Int} (o : 0 < n) (l : -n < j) (r : j < n)
    (c : i ≠ 0) : n * i + j ≠ 0 := by
  by_cases e : 0 < i
  · have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ i by omega) (Int.le_of_lt o)
    rw [Int.mul_one] at z;omega
  have z := Int.mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.le_of_lt o)
  rw [Int.mul_neg,Int.mul_one] at z;omega

theorem bound (f : A → Int) (l : List A) :
    ∃ n : Int, 0 < n ∧ ∀ u ∈ l, -n < f u ∧ f u < n := by
  induction l with
  | nil => exact ⟨1,by omega,by simp⟩
  | cons a l ih =>
    obtain ⟨n,h,b⟩ := ih
    refine ⟨max (max (1 + f a) (1 - f a)) n,by omega,?_⟩
    intro u p
    rcases List.mem_cons.mp p with rfl|v
    · omega
    have := b u v
    omega

theorem distinct (a : Profile w) (l : List (Site w)) :
    ∃ g, ∀ u ∈ l, gap a u g = 0 → matchesAt a u.1 u.2 := by
  classical
  induction l with
  | nil => exact ⟨flat w,by simp⟩
  | cons b l ih =>
    obtain ⟨x,h⟩ := ih
    by_cases e : matchesAt a b.1 b.2
    · refine ⟨x,?_⟩
      intro u k m
      rcases List.mem_cons.mp k with rfl|v
      · exact e
      exact h _ v m
    have g : ∃ y, gap a b y ≠ 0 := by
      apply Classical.byContradiction
      intro d
      exact e (fun y => Int.sub_eq_zero.mp (Classical.byContradiction
        (fun o => d ⟨y,o⟩)))
    obtain ⟨y,t⟩ := g
    obtain ⟨n,o,s⟩ := bound (fun u => gap a u y) (b :: l)
    refine ⟨mix n x y,?_⟩
    intro u p z
    rw [gapMix] at z
    have j := s u p
    have q : gap a u x = 0 :=
      Classical.byContradiction (fun m => dominates o j.1 j.2 m z)
    rcases List.mem_cons.mp p with rfl|v
    · rw [q,Int.mul_zero,Int.zero_add] at z;exact False.elim (t z)
    exact h _ v q

end F17.BinderPrices
