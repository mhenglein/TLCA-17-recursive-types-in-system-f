import FrontierResearch.BinderPrices.Choice

/-! Translation at a universal. Subtract the tag cost from
the second price before taking the larger shift. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open ChargedTests (freeRates tracks trackMore)

noncomputable def sumAt (g : Rates w) (t) (f : Prices w) (p) :=
  occurrences w t f p + charge g t p

theorem shiftZero (g : Rates w) (f t p) (k : w.ty.arg p = 0) :
    sumAt g (.all t) f p = sumAt g t (front (atZeroRate _) f) (w.ty.result p) := by
  simp only [sumAt,charge,total,fee,k,if_true,Int.zero_add,occurrences]

theorem shiftTwo (g : Rates w) (f t p) (k : w.ty.arg p ≠ 0) :
    sumAt g (.all t) f p = max
      (sumAt g t (front (atZeroRate _) f) (w.ty.result p))
      (sumAt g t (front g.term f) (w.ty.result p) - weight g.label (w.ty.arg p)) := by
  have e : ∀ i p, front g.term f i p =
      front (atZeroRate _) f i p + front g.term (zeros w) i p := by
    rintro (_|i) p
    · exact (Int.zero_add _).symm
    exact (Int.add_zero _).symm
  simp only [sumAt,charge,total,fee,if_neg k,occurrences,amount]
  rw [occAdd w _ _ _ t e]
  omega

theorem shiftArrow (g : Rates w) (f a b p) :
    sumAt g (.arr a b) f p =
      sumAt g b f (w.tm.result p) - weight (sumAt g a f) (w.tm.arg p) := by
  unfold sumAt charge
  rw [occurrences,total,plus]
  omega

theorem shift (g : Rates w) (t : Ty) {f σ τ} (o : high σ)
    (h : tracks f σ τ) :
    moves (sumAt g t f) (interp (freeRates w) t σ) (interp g t τ) := by
  induction t generalizing f σ τ with
  | var i =>
    intro p r
    simp only [sumAt,charge,total,occurrences,Int.add_zero]
    exact h i p r
  | arr a b i j =>
    intro p r
    rw [shiftArrow,interp,interp]
    exact residual (i o h) _ (j o h _) _
  | all t ih =>
    intro p r
    by_cases k : w.ty.arg p = 0
    · rw [restrict _ _ _ _ _ k,restrict _ _ _ _ _ k,shiftZero g _ _ _ k]
      constructor
      · intro a P m
        exact (ih (highAdd o m) (trackMore h unchanged) _ r).mp (a P m)
      intro a P m
      exact (ih (highAdd o m) (trackMore h unchanged) _ r).mpr (a P m)
    rw [onlyZero _ _ _ _ k,binary _ _ _ _ _ k,shiftTwo g _ _ _ k]
    have x := highAdd o (show upper (zero _) from raised _)
    have l := ih x (trackMore h unchanged) (w.ty.result p)
    have q := ih x (trackMore h (liftZero g.term)) (w.ty.result p)
    exact sharper (upward _ _ x (w.ty.result p)) l
      (z := fun n => interp g t (front (above g.term) τ) (w.ty.result p)
        (n + weight g.label (w.ty.arg p)))
      (b := sumAt g t (front g.term f) (w.ty.result p) - weight g.label (w.ty.arg p))
      (by intro u;rw [q u];apply iff_of_eq;congr 1;omega) r

theorem atTest (g : Rates w) (t p r) :
    test (freeRates w) t p r ↔ test g t p (r + charge g t p) := by
  have z : high (empty w.D Int) := fun _ _ _ _ _ e => e
  have h := shift g t (f := zeros w) (τ := empty _ _) z (fun _ => unchanged) p r
  rwa [sumAt,occZero,atZeroRate,Int.zero_add] at h

end F17.BinderPrices
