import FrontierResearch.FamilyTraces.Typing

/-! An auxiliary request in just one coordinate suffices to discharge the entire grid. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def transfers (w : ι → Web) (e : Tm) (P Q : Test w) :=
  ∀ (p : Terms w) (l : ∀ i, Bag (w i).D),
    (∀ i, table (w i) e (p i) (l i)) → grid P l → Q p

theorem entry {n s t e} (h : Has n [] e (.arr s t)) (m : Menu w) (σ) :
    transfers w e (test m s σ) (test m t σ) := by
  have a := typed (w := w) (m := m) (R := fun i => Bag (w i).D)
    (ξ := fun _ => empty _ _) (ρ := fun _ => empty _ _) (σ := σ) h
    (by intro j; simp only [empty,missing]; exact m.all _) (by intro i b k; simp at k)
  intro p l b
  have u := a (fun i => (w i).tm.code (l i) (p i)) fun i => ⟨0,b i⟩
  simp only [test,Slot.left,Slot.right] at u
  exact u

theorem both {e d : Tm} {P Q : Test w} {p q : Terms w}
    (u : transfers w e P Q) (v : transfers w d Q P)
    (h : ∀ i, trace (w i) e d (p i) (q i)) : P p ↔ Q q := by
  constructor
  · exact fun a => u _ _ (fun i => (h i).1) ((atSingles _ _).mpr a)
  intro a
  obtain ⟨l,k⟩ := Classical.skolem.mp fun i => (h i).2
  apply v _ (fun i => single (q i) + l i) (fun i => (k i).1)
  intro x hx
  classical
  by_cases z : ∀ i, x i = q i
  · exact (funext z : x = q).symm ▸ a
  obtain ⟨j,jx⟩ := Classical.not_forall.mp z
  apply u _ (fun i => if x i = q i then single (p i) else 0)
  · intro i
    split
    · rename_i eq
      rw [eq]
      exact (h i).1
    · rename_i ne
      exact (listed (h i).1 (k i).2 (hx i)).resolve_left fun g => ne g.1
  exact atEmpty j (if_neg jx)

theorem compare {n s t e d} (u : Has n [] e (.arr s t)) (v : Has n [] d (.arr t s))
    {p q : Terms w} (h : ∀ i, trace (w i) e d (p i) (q i)) (m : Menu w) (σ) :
    test m s σ p ↔ test m t σ q :=
  both (entry u m σ) (entry v m σ) h

end F17.FamilyTraces
