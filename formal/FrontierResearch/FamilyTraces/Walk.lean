import FrontierResearch.FamilyTraces.Trace

/-! A walk fixes the syntactic path across every coordinate. Domain choices may use different members of their respective bags. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

def terms (w : ι → Web) (p : Terms w) : Terms w := fun i => (w i).tm.result (p i)
def types (w : ι → Web) (p : Terms w) : Terms w := fun i => (w i).ty.result (p i)
def picks (w : ι → Web) (p q : Terms w) :=
  ∀ i, member (q i) ((w i).tm.arg (p i))

/-- At the endpoint, b is true for positive occurrences. -/
inductive Visit (w : ι → Web) (x : Terms w) : Bool → Nat → Ty → Terms w → Prop where
  | hit {j} : Visit w x true j (.var j) x
  | arg {p q b a c j} : picks w p q → Visit w x (!b) j a q → Visit w x b j (.arr a c) p
  | ret {p b a c j} : Visit w x b j c (terms w p) → Visit w x b j (.arr a c) p
  | body {p b t j} : Visit w x b (j+1) t (types w p) → Visit w x b j (.all t) p

def change : Bool → Prop → Prop → Prop
  | true, u, v => u ∧ ¬v
  | false, u, v => v ∧ ¬u

theorem arrowChange {b : Bool} {u v : Prop} {p q : Test w} {z : Terms w}
    (h : change b ((∀ y, picks w z y → p y) → u) ((∀ y, picks w z y → q y) → v)) :
    change b u v ∨ ∃ y, picks w z y ∧ change (!b) (p y) (q y) := by
  cases b <;> simp only [change,Bool.not_false,Bool.not_true] at *
  · obtain ⟨k,f⟩ := h
    have a := Classical.byContradiction fun n => f fun r => False.elim (n r)
    by_cases e : ∀ y, picks w z y → q y
    · exact .inl ⟨k e,fun s => f fun _ => s⟩
    obtain ⟨y,r⟩ := Classical.not_forall.mp e
    exact .inr ⟨y,Classical.byContradiction fun n => r fun i => False.elim (n i),
      a y (Classical.byContradiction fun n => r fun i => False.elim (n i)),fun c => r fun _ => c⟩
  · obtain ⟨k,f⟩ := h
    have a := Classical.byContradiction fun n => f fun r => False.elim (n r)
    by_cases e : ∀ y, picks w z y → p y
    · exact .inl ⟨k e,fun s => f fun _ => s⟩
    obtain ⟨y,r⟩ := Classical.not_forall.mp e
    exact .inr ⟨y,Classical.byContradiction fun n => r fun i => False.elim (n i),
      a y (Classical.byContradiction fun n => r fun i => False.elim (n i)),fun c => r fun _ => c⟩

theorem walk (m : Menu w) {j σ τ} {x : Terms w}
    (diff : ∀ i y, σ i y → ¬ τ i y → i = j ∧ y = x) (mono : ∀ i y, τ i y → σ i y)
    (t : Ty) (p : Terms w) (b : Bool)
    (h : change b (test m t σ p) (test m t τ p)) : Visit w x b j t p := by
  induction t generalizing j σ τ p b with
  | var i =>
    cases b with
    | false => exact False.elim (h.2 (mono i p h.1))
    | true =>
      obtain ⟨rfl,rfl⟩ := diff i p h.1 h.2
      exact .hit
  | arr a c f g =>
    rcases arrowChange (w := w) (p := test m a σ) (q := test m a τ)
      (z := p) (u := test m c σ (terms w p)) (v := test m c τ (terms w p)) h with k|⟨q,r,k⟩
    · exact .ret (g diff mono _ _ k)
    exact .arg r (f diff mono _ _ k)
  | all t f =>
    have step (P : Test w)
        (k : change b (test m t (front P σ) (types w p)) (test m t (front P τ) (types w p))) :
        Visit w x b j (.all t) p := by
      apply Visit.body
      apply f _ _ _ _ k
      · rintro (_|i) y r z
        · exact False.elim (z r)
        obtain ⟨rfl,e⟩ := diff i y r z
        exact ⟨rfl,e⟩
      · rintro (_|i) y r
        · exact r
        exact mono i y r
    cases b <;> apply Classical.byContradiction <;> intro n <;> apply h.2 <;> intro L P r e <;>
      apply Classical.byContradiction <;> intro z <;> exact n (step P ⟨h.1 L P r e,z⟩)

end F17.FamilyTraces
