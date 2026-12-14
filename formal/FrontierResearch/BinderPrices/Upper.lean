import FrontierResearch.PairedTraces.Survive

/-! Integer prices closed under increase. The empty tag must
accept every such predicate for compound instantiations. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

def upper (P : Value A Int) := ∀ a i j, i ≤ j → P a i → P a j
def above (f : A → Int) : Value A Int := fun a i => f a ≤ i
def zero (A : Type) : Value A Int := above (fun _ => 0)

def permits (m : Rates w) (L : Value w.L Int) (P : Value w.D Int) :=
  (L = noneV _ _ ∧ upper P) ∨ (L = priced (fun _ => 0) ∧ P = zero _) ∨
    (L = priced m.label ∧ P = above m.term)

theorem raised (g : A → Int) : upper (above g) :=
  fun _ _ _ e h => Int.le_trans h e

theorem possible {m : Rates w} {L P} (h : permits m L P) : upper P := by
  rcases h with h|⟨_,rfl⟩|⟨_,rfl⟩
  · exact h.2
  · exact raised _
  exact raised _

def interp (m : Rates w) : Ty → Env w.D Int → Value w.D Int
  | .var i, σ => σ i
  | .arr a b, σ => fun p r => ∀ u, supply (interp m a σ) (w.tm.arg p) u →
      interp m b σ (w.tm.result p) (r+u)
  | .all b, σ => fun p r => ∀ L P, permits m L P → ∀ u, supply L (w.ty.arg p) u →
      interp m b (front P σ) (w.ty.result p) (r+u)

theorem upward (m : Rates w) (t : Ty) {σ} (h : ∀ i, upper (σ i)) :
    upper (interp m t σ) := by
  induction t generalizing σ with
  | var i => exact h i
  | arr _ _ _ ih =>
    intro p i j l a u b
    exact ih h _ _ _ (Int.add_le_add_right l _) (a u b)
  | all _ ih =>
    intro p i j l a L P k u b
    have o : ∀ i, upper (front P σ i) := by
      rintro (_|i)
      · exact possible k
      exact h i
    exact ih o _ _ _ (Int.add_le_add_right l _) (a L P k u b)

theorem weak (m : Rates w) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Rates w) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]

end F17.BinderPrices
