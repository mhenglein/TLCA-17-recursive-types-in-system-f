import FrontierResearch.ChargedTests.Shift

/-! At a universal with no demand, any assignment of prices
is available. A nonempty demand selects one fixed pair. -/
namespace F17.ChargedTests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost)
open ExactResources.Cost

variable {w : Web}
open ExactResources (weight weightZero weightOne weightSum consB)


structure Rates (w : Web) where
  label : w.L → Int
  term : w.D → Int

def freeRates (w : Web) : Rates w := ⟨fun _ => 0,fun _ => 0⟩

def market (g : Rates w) : Menu w Int where
  permits L P := L = noneV w.L Int ∨ (L = priced g.label ∧ P = priced g.term)
  all _ := .inl rfl

theorem unrestricted (g : Rates w) (σ t p r) (k : w.ty.arg p = 0) :
    interp (market g) (.all t) σ p r ↔
    ∀ P, interp (market g) t (front P σ) (w.ty.result p) r := by
  simp only [interp,k]
  constructor
  · intro h P
    simpa using h _ P (.inl rfl) 0 ((zeroSupply _ _).mpr rfl)
  intro h L P _ u a
  rw [(zeroSupply _ _).mp a,Int.add_zero]
  exact h P

theorem noEmpty {A : Type} (k : Bag A) (h : k ≠ 0) (r) :
    ¬ supply (noneV A Int) k r := by
  obtain ⟨l,rfl⟩ := listRep k
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l =>
    rw [← consB,addSupply]
    rintro ⟨i,_,v,_⟩
    exact (oneSupply _ _ _).mp v

theorem fixed (g : Rates w) (σ t p r) (k : w.ty.arg p ≠ 0) :
    interp (market g) (.all t) σ p r ↔
    interp (market g) t (front (priced g.term) σ) (w.ty.result p)
      (r + weight g.label (w.ty.arg p)) := by
  constructor
  · intro h
    exact h _ _ (.inr ⟨rfl,rfl⟩) _ ((exactly _ _ _).mpr rfl)
  rintro h L P (rfl|⟨rfl,rfl⟩) u a
  · exact False.elim (noEmpty _ k _ a)
  rwa [(exactly _ _ _).mp a]

def Plan (w : Web) : Ty → Type
  | .var _ => Unit
  | .arr a b => (w.D → Plan w a) × Plan w b
  | .all t => (w.D → Int) × Plan w t

def standard (w : Web) : (t : Ty) → Plan w t
  | .var _ => ()
  | .arr a b => (fun _ => standard w a, standard w b)
  | .all t => (fun _ => 0, standard w t)

abbrev Prices (w : Web) := Nat → w.D → Int
def zeros (w : Web) : Prices w := fun _ _ => 0

noncomputable def bill (g : Rates w) : (t : Ty) → Plan w t → Prices w → w.D → Int
  | .var i, _, f, p => f i p
  | .arr a b, π, f, p => bill g b π.2 f (w.tm.result p) -
      weight (fun q => bill g a (π.1 q) f q) (w.tm.arg p)
  | .all t, π, f, p => by
    classical
    exact if w.ty.arg p = 0 then bill g t π.2 (front π.1 f) (w.ty.result p)
      else bill g t π.2 (front g.term f) (w.ty.result p) - weight g.label (w.ty.arg p)

end F17.ChargedTests
