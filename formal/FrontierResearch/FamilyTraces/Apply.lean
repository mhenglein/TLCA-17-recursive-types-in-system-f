import FrontierResearch.FamilyTraces.Test

/-! Simultaneous application takes one witness bag per coordinate. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def together (P : Rel A) (x : ∀ i, Value (A i) (R i)) :=
  ∀ p, (∀ i, present (x i) (p i)) → P p

theorem request {A' B' : Type} (s : Slot A' B') {R' : Type} [Cost R'] {f : Value B' R'}
    {x : Value A' R'} {p} (h : present (ap s f x) p) :
    ∃ l, present f (s.code l p) ∧ fits (present x) l := by
  obtain ⟨_,l,i,j,u,v,_⟩ := h
  exact ⟨l,⟨i,u⟩,provides (presentSupports _) v⟩

theorem offered {R' A' B' : Type} [Cost R'] (s : Slot A' B')
    {f : Value B' R'} {x : Value A' R'} {p} (h : present f p)
    (b : supply x (s.arg p) 0) : present (ap s f x) (s.result p) := by
  obtain ⟨r,a⟩ := h
  exact ⟨r+0,_,r,0,by rwa [s.eta],b,rfl⟩

omit [∀ i, Cost (R i)] in
theorem covered {P : Rel A} {x : ∀ i, Value (A i) (R i)} {l}
    (v : together P x) (h : ∀ i, fits (present (x i)) (l i)) : grid P l :=
  fun p q => v p fun i => (fitsMembers _ _).mp (h i) _ (q i)

theorem arrows (m : Menu w) {a b σ} {f x : ∀ i, Value (w i).D (R i)}
    (u : together (test m (.arr a b) σ) f) (v : together (test m a σ) x) :
    together (test m b σ) (fun i => ap (w i).tm (f i) (x i)) := by
  intro p h
  obtain ⟨l,k⟩ := Classical.skolem.mp fun i => request (w i).tm (h i)
  have e := u (fun i => (w i).tm.code (l i) (p i)) fun i => (k i).1
  simp only [test,Slot.left,Slot.right] at e
  exact e (covered v fun i => (k i).2)

theorem poly (m : Menu w) {b σ} {P} {f : ∀ i, Value (w i).D (R i)}
    {x : ∀ i, Value (w i).L (R i)} (u : together (test m (.all b) σ) f)
    (v : m.permits (fun i => present (x i)) P) :
    together (test m b (front P σ)) (fun i => ap (w i).ty (f i) (x i)) := by
  intro p h
  obtain ⟨l,k⟩ := Classical.skolem.mp fun i => request (w i).ty (h i)
  have e := u (fun i => (w i).ty.code (l i) (p i)) fun i => (k i).1
  simp only [test,Slot.left,Slot.right] at e
  exact e _ _ v fun i => (k i).2

end F17.FamilyTraces
