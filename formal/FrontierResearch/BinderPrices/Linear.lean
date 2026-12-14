import FrontierResearch.BinderPrices.Amounts

/-! Integer combinations of tariffs, before taking maxima. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

def mix (n : Int) (f g : Rates w) : Rates w :=
  ⟨fun i => n * f.label i + g.label i,fun i => n * f.term i + g.term i⟩

def flat (w : Web) : Rates w := ⟨fun _ => -1,atZeroRate _⟩

theorem linear (w : Web) (n : Int) (f g h : Prices w)
    (e : ∀ i p, h i p = n * f i p + g i p) (t : Ty) :
    occurrences w t h = fun p => n * occurrences w t f p + occurrences w t g p := by
  induction t generalizing f g h with
  | var i => exact funext (e i)
  | arr a b x y =>
    funext p
    simp only [occurrences,x _ _ _ e,y _ _ _ e,plus,times,Int.mul_sub]
    omega
  | all a x =>
    funext p
    have v : ∀ i p, front (atZeroRate _) h i p =
        n * front (atZeroRate _) f i p + front (atZeroRate _) g i p := by
      rintro (_|i) p
      · change (0 : Int) = n * 0 + 0;omega
      exact e i p
    simp only [occurrences,x _ _ _ v]

theorem mixed (n : Int) (f g : Rates w) (t p) :
    amount w t p (mix n f g) = n * amount w t p f + amount w t p g := by
  have u : ∀ i p, front (mix n f g).term (zeros w) i p =
      n * front f.term (zeros w) i p + front g.term (zeros w) i p := by
    rintro (_|i) p
    · rfl
    change (0 : Int) = n * 0 + 0;omega
  unfold amount
  rw [linear w n _ _ _ u]
  simp only [mix,plus,times,Int.mul_sub]
  omega

theorem flatMass (w : Web) (t p) : amount w t p (flat w) = mass (w.ty.arg p) := by
  have e : front (flat w).term (zeros w) = zeros w := by
    funext i;cases i <;> rfl
  rw [amount,e,occZero]
  change (0:Int) - weight (fun _ => -1) _ = mass _
  have q := times (-1) (fun _ : w.L => 1) (w.ty.arg p)
  simp only [Int.mul_one] at q
  rw [q,mass];omega

theorem occAdd (w : Web) (f g h : Prices w) (t : Ty)
    (e : ∀ i p, h i p = f i p + g i p) (p) :
    occurrences w t h p = occurrences w t f p + occurrences w t g p := by
  have v := linear w 1 f g h (fun i p => by simpa using e i p) t
  simp only [v,Int.one_mul]

end F17.BinderPrices
