import FrontierResearch.BinderPrices.Linear

/-! An empty demand, a forced zero price and a binary choice. -/
namespace F17.BinderPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB weight weightZero
  weightOne weightSum)
open ChargedTests (Rates moves residual reprice up down priced exactly Prices zeros within widen atZero)
open scoped ChargedTests

variable {w v : Web} {A B : Type}

open ChargedTests (freeRates labelZero)

theorem restrict (g : Rates w) (σ t p r) (k : w.ty.arg p = 0) :
    interp g (.all t) σ p r ↔
    ∀ P, upper P → interp g t (front P σ) (w.ty.result p) r := by
  simp only [interp,k]
  constructor
  · intro h P o
    simpa using h _ P (.inl ⟨rfl,o⟩) 0 ((zeroSupply _ _).mpr rfl)
  intro h _ P a u b
  rw [(zeroSupply _ _).mp b,Int.add_zero]
  exact h P (possible a)

theorem binary (g : Rates w) (σ t p r) (k : w.ty.arg p ≠ 0) :
    interp g (.all t) σ p r ↔
    interp g t (front (zero _) σ) (w.ty.result p) r ∧
    interp g t (front (above g.term) σ) (w.ty.result p)
      (r + weight g.label (w.ty.arg p)) := by
  constructor
  · intro h
    constructor
    · have j := h _ _ (.inr (.inl ⟨rfl,rfl⟩)) _ ((exactly _ _ _).mpr rfl)
      rwa [labelZero,Int.add_zero] at j
    exact h _ _ (.inr (.inr ⟨rfl,rfl⟩)) _ ((exactly _ _ _).mpr rfl)
  rintro ⟨x,y⟩ L P (⟨rfl,_⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) u o
  · exact False.elim (ChargedTests.noEmpty _ k _ o)
  · rwa [(exactly _ _ _).mp o,labelZero,Int.add_zero]
  rwa [(exactly _ _ _).mp o]

theorem onlyZero (σ t p r) (k : w.ty.arg p ≠ 0) :
    interp (freeRates w) (.all t) σ p r ↔
    interp (freeRates w) t (front (zero _) σ) (w.ty.result p) r := by
  rw [binary _ _ _ _ _ k,freeRates,labelZero,Int.add_zero]
  exact ⟨And.left,fun h => ⟨h,h⟩⟩

def high (σ : Env A Int) := ∀ i, upper (σ i)

theorem highAdd {σ : Env A Int} {x} (o : high σ) (a : upper x) : high (front x σ) := by
  rintro (_|i)
  · exact a
  exact o i

theorem stays {x : Value A Int} (a : upper x) (g : A → Int) :
    upper (reprice g x) :=
  fun _ _ _ h s => a _ _ _ (Int.sub_le_sub_right h _) s

theorem liftZero (g : A → Int) : moves g (zero _) (above g) := by
  intro p r
  simp only [zero,above]
  omega

theorem unchanged {x : Value A Int} : moves (atZeroRate _) x x := by
  intro p r;rw [atZeroRate,Int.add_zero]

theorem sharper {x y z : Int → Prop} {a b : Int}
    (u : ∀ i j, i ≤ j → x i → x j)
    (h : ∀ r, x r ↔ y (r+a)) (j : ∀ r, x r ↔ z (r+b)) (r) :
    x r ↔ y (r + max a b) ∧ z (r + max a b) := by
  rw [show r + max a b = (r + max a b - a) + a by omega,← h]
  rw [show r + max a b - a + a = (r + max a b - b) + b by omega,← j]
  constructor
  · exact fun v => ⟨u _ _ (by omega) v,u _ _ (by omega) v⟩
  rintro ⟨c,d⟩
  rcases Int.le_total a b with e|e
  · exact u _ _ (by omega) d
  exact u _ _ (by omega) c

end F17.BinderPrices
