import FrontierResearch.FamilyPrices.Pair

/-! A token seen on both signs is shared at this particular invocation. Monotonicity only needs to know the tokens that can be visited. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

def sees (W : Web) : Ty → W.D → Nat → W.D → Bool → Prop
  | .var i, b, j, x, s => i = j ∧ b = x ∧ s = true
  | .arr u t, b, j, x, s =>
      (∃ z, member z (W.tm.arg b) ∧ sees W u z j x (!s)) ∨ sees W t (W.tm.result b) j x s
  | .all t, b, j, x, s => sees W t (W.ty.result b) (j+1) x s

def shared (W : Web) (t : Ty) (b : W.D) (x : W.D) :=
  sees W t b 0 x true ∧ sees W t b 0 x false

def small (W : Web) (k : Nat) (t : Ty) (b : W.D) :=
  ∃ f : Fin k → W.D, ∀ x, shared W t b x → ∃ i, f i = x

def bounded (W : Web) (k : Nat) : Ty → W.D → Prop
  | .var _, _ => True
  | .arr u t, b => (∀ z, member z (W.tm.arg b) → bounded W k u z) ∧ bounded W k t (W.tm.result b)
  | .all t, b => (W.ty.arg b = 0 → small W k t (W.ty.result b)) ∧ bounded W k t (W.ty.result b)

def leq (P Q : Fee V W) (x : W.D) := ∀ a r, P a (fun _ => x) r → Q a (fun _ => x) r

theorem mono (c : Tariff V W) (t : Ty) (b : W.D) (σ τ : Nat → Fee V W)
    (pos : ∀ j x, sees W t b j x true → leq (σ j) (τ j) x)
    (neg : ∀ j x, sees W t b j x false → leq (τ j) (σ j) x)
    (a r) (h : read c t σ b a r) : read c t τ b a r := by
  induction t generalizing a b σ τ r with
  | var j => exact pos j b ⟨rfl,rfl,rfl⟩ a r h
  | arr u t f g =>
    rw [readArr] at h ⊢
    intro d y
    apply g _ _ _ (fun j x e => pos j x (.inr e)) (fun j x e => neg j x (.inr e))
    apply h d
    apply ChargedTests.widen _ y
    intro p i l z o
    exact f z _ _ (fun j x e => neg j x (.inl ⟨_,o,e⟩)) (fun j x e => pos j x (.inl ⟨_,o,e⟩)) p i (l z o)
  | all t g =>
    have move (P : Fee V W) :
        read c t (front P σ) (W.ty.result b) (V.ty.result a) r →
        read c t (front P τ) (W.ty.result b) (V.ty.result a) r := by
      apply g
      · rintro (_|j) x e
        · exact fun _ _ => id
        exact pos j x e
      · rintro (_|j) x e
        · exact fun _ _ => id
        exact neg j x e
    rw [readAll] at h ⊢
    exact ⟨move _ h.1,fun x y p => move _ (h.2 x y p)⟩

end F17.FamilyPrices
