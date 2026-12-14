import FrontierResearch.PairedTraces.Raw

/-! Each coordinate may have a different web and a different cost monoid.
For a domain we test all ways of choosing one demand at each coordinate. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

abbrev Rel (A : ι → Type) := (∀ i, A i) → Prop
abbrev Terms (w : ι → Web) := ∀ i, (w i).D
abbrev Labels (w : ι → Web) := ∀ i, Pred (w i).L
abbrev Test (w : ι → Web) := Terms w → Prop

def grid (P : Rel A) (l : ∀ i, Bag (A i)) :=
  ∀ x, (∀ i, member (x i) (l i)) → P x

theorem atSingles (P : Rel A) (x) : grid P (fun i => single (x i)) ↔ P x := by
  constructor
  · exact fun h => h x fun i => (atOne _ _).mpr rfl
  intro h y e
  have : y = x := funext fun i => (atOne _ _).mp (e i)
  exact this.symm ▸ h

theorem atEmpty {P : Rel A} {l : ∀ i, Bag (A i)} (j : ι) (h : l j = 0) :
    grid P l := by
  intro x v
  have e := v j
  rw [h] at e
  exact False.elim ((fitsMembers _ _).mp (fitsEmpty (nothing _)) _ e)

structure Menu (w : ι → Web) where
  permits : Labels w → Test w → Prop
  all : ∀ P, permits (fun i => nothing (w i).L) P

def test (m : Menu w) : Ty → (Nat → Test w) → Test w
  | .var i, σ => σ i
  | .arr a b, σ => fun p =>
      grid (test m a σ) (fun i => (w i).tm.arg (p i)) →
      test m b σ (fun i => (w i).tm.result (p i))
  | .all b, σ => fun p => ∀ L P, m.permits L P →
      (∀ i, fits (L i) ((w i).ty.arg (p i))) →
      test m b (front P σ) (fun i => (w i).ty.result (p i))

theorem weak (m : Menu w) (t k P σ) :
    test m (Ty.liftAt k t) (add k P σ) = test m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,test,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,test,f,g]
  | all b h => simp only [Ty.liftAt,test,← next,h]

theorem substTy (m : Menu w) (t k u σ) :
    test m (Ty.put k u t) σ = test m t (add k (test m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,test,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,test,add]
    simp [Ty.put,test,add,h,e]
  | arr a b f g => simp only [Ty.put,test,f,g]
  | all b h => simp only [Ty.put,test,h,front,weak,← next]

end F17.FamilyTraces
