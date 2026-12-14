import FrontierResearch.ChargedTests.Rates

/-! Reindex independently at each unrestricted universal.
The plan may differ between distinct domain demands. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)


def tracks (f : Prices w) (σ τ : Env w.D Int) := ∀ i, moves (f i) (σ i) (τ i)

theorem trackMore {f : Prices w} {σ τ} (h : tracks f σ τ) {u x y} (a : moves u x y) :
    tracks (front u f) (front x σ) (front y τ)
  | 0 => a
  | i+1 => h i

theorem labelZero {A : Type} (l : Bag A) : weight (fun _ => 0) l = 0 := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [← consB,weightSum,ih]

theorem translate (g : Rates w) (t : Ty) (π : Plan w t) {f σ τ}
    (h : tracks f σ τ) : moves (bill g t π f)
      (interp (market (freeRates w)) t σ) (interp (market g) t τ) := by
  induction t generalizing f σ τ with
  | var i => exact h i
  | arr a b i j =>
    intro p r
    apply residual (f := fun q => bill g a (π.1 q) f q)
      (fun q => i (π.1 q) h q) _ (j π.2 h (w.tm.result p)) r
  | all t ih =>
    intro p r
    by_cases k : w.ty.arg p = 0
    · rw [unrestricted _ _ _ _ _ k,unrestricted _ _ _ _ _ k]
      simp only [bill,k,if_true]
      constructor
      · intro a Q
        exact (ih π.2 (trackMore h (down π.1 Q)) _ r).mp (a _)
      intro a P
      exact (ih π.2 (trackMore h (up π.1 P)) _ r).mpr (a _)
    rw [fixed _ _ _ _ _ k,fixed _ _ _ _ _ k]
    simp only [bill,if_neg k,freeRates,labelZero,Int.add_zero,Int.sub_add_cancel,
      Int.add_assoc]
    have u : moves g.term (priced (freeRates w).term) (priced g.term) := by
      intro q v
      simp only [priced,freeRates]; omega
    exact ih π.2 (trackMore h u) _ r

noncomputable def amount (g : Rates w) (t : Ty) (π : Plan w t) (p) :=
  bill g t π (zeros w) p

theorem shiftTest (g : Rates w) (t : Ty) (π : Plan w t) (p r) :
    test (market (freeRates w)) t p r ↔
    test (market g) t p (r + amount g t π p) :=
  translate g t π (f := zeros w) (σ := empty _ _) (τ := empty _ _) (fun _ _ _ => Iff.rfl) p r

end F17.ChargedTests
