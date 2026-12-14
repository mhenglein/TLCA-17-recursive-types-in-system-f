import FrontierResearch.BinderPrices.Transport

/-! The contribution local to a binder sees occurrences of
that one variable, including through deeper quantifiers. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

def atZeroRate (A : Type) : A → Int := fun _ => 0

theorem plus (f g : A → Int) (l) :
    weight (fun x => f x + g x) l = weight f l + weight g l := by
  obtain ⟨k,rfl⟩ := listRep l
  induction k with
  | nil => exact (Int.add_zero _).symm
  | cons a k h =>
    rw [← consB,weightSum,weightSum,weightSum,h,weightOne,weightOne,weightOne];omega

theorem times (n : Int) (f : A → Int) (l) :
    weight (fun x => n * f x) l = n * weight f l := by
  obtain ⟨k,rfl⟩ := listRep l
  induction k with
  | nil => exact (Int.mul_zero _).symm
  | cons a k h => rw [← consB,weightSum,weightSum,h,weightOne,weightOne,Int.mul_add]

def mass (l : Bag A) := weight (fun _ => 1) l

theorem massPositive (l : Bag A) (k : l ≠ 0) : 0 < mass l := by
  obtain ⟨m,rfl⟩ := listRep l
  have e : mass (bag m) = (m.length : Int) := by
    clear k
    unfold mass
    induction m with
    | nil => rfl
    | cons a m h => rw [← consB,weightSum,weightOne,h,List.length_cons];omega
  rw [e]
  cases m with
  | nil => exact False.elim (k rfl)
  | cons _ _ => simp

def occurrences (w : Web) : Ty → Prices w → w.D → Int
  | .var i, f, p => f i p
  | .arr s t, f, p => occurrences w t f (w.tm.result p) -
      weight (occurrences w s f) (w.tm.arg p)
  | .all t, f, p => occurrences w t (front (atZeroRate _) f) (w.ty.result p)

theorem occZero (t : Ty) : occurrences w t (zeros w) = atZeroRate _ := by
  induction t with
  | var _ => rfl
  | arr a b i j =>
    funext p
    rw [occurrences,i,j,show atZeroRate w.D = (fun _ => 0) from rfl,
      ChargedTests.labelZero];rfl
  | all t h =>
    have e : front (atZeroRate w.D) (zeros w) = zeros w := by
      funext i;cases i <;> rfl
    funext p
    rw [occurrences,e,h];rfl

def amount (w : Web) (t : Ty) (p : w.D) (g : Rates w) :=
  occurrences w t (front g.term (zeros w)) (w.ty.result p) - weight g.label (w.ty.arg p)

def total (w : Web) (c : Ty → w.D → Int) : Ty → w.D → Int
  | .var _, _ => 0
  | .arr a b, p => total w c b (w.tm.result p) - weight (total w c a) (w.tm.arg p)
  | .all b, p => c b p + total w c b (w.ty.result p)

noncomputable def fee (g : Rates w) (t : Ty) (p : w.D) : Int := by
  classical
  exact if w.ty.arg p = 0 then 0 else max 0 (amount w t p g)

noncomputable def charge (g : Rates w) := total w (fee g)

end F17.BinderPrices
