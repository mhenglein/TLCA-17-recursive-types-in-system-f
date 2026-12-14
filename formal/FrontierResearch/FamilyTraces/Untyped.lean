import FrontierResearch.FamilyTraces.Trace

/-! An arbitrary-arity version of the raw comparison. These laws depend on the token operations alone. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

structure Reading (w : ι → Web) where
  term : Test w
  label : Rel (fun i => (w i).L)
  arrow : ∀ (l : ∀ i, Bag (w i).D) (p : Terms w), term (fun i => (w i).tm.code (l i) (p i)) ↔ (grid term l → term p)
  poly : ∀ (l : ∀ i, Bag (w i).L) (p : Terms w), term (fun i => (w i).ty.code (l i) (p i)) ↔ (grid label l → term p)

theorem join {P : Rel A} (l) (u : grid P l) :
    together P (fun i => showBag (R i) (l i)) :=
  fun _ k => u _ fun i => (k i).choose_spec.1

variable [Nonempty ι] (b : Reading w)

theorem untyped (t : Tm) {ξ : ∀ i, Env (w i).L (R i)} {ρ : ∀ i, Env (w i).D (R i)}
    (k : ∀ j, together b.label (fun i => ξ i j)) (v : ∀ j, together b.term (fun i => ρ i j)) :
    together b.term (fun i => val (w i) t (ξ i) (ρ i)) := by
  induction t generalizing ξ ρ with
  | var j => exact v j
  | app t u f g =>
    intro p h
    obtain ⟨l,z⟩ := Classical.skolem.mp fun i => request (w i).tm (h i)
    exact (b.arrow l p).mp (f k v _ fun i => (z i).1) (covered (g k v) fun i => (z i).2)
  | inst t a f =>
    intro p h
    obtain ⟨l,z⟩ := Classical.skolem.mp fun i => request (w i).ty (h i)
    have y : together b.label (fun i => tag a (ξ i)) := by
      cases a with
      | var j => exact k j
      | _ => exact fun _ g => False.elim (g (Classical.choice (inferInstance : Nonempty ι))).choose_spec
    exact (b.poly l p).mp (f k v _ fun i => (z i).1) (covered y fun i => (z i).2)
  | lam a t f =>
    intro p h
    let l i := (w i).tm.arg (p i)
    let x i := showBag (R i) (l i)
    have eq : (fun i => (w i).tm.code (l i) ((w i).tm.result (p i))) = p := funext fun i => (w i).tm.eta _
    rw [← eq,b.arrow]
    intro y
    apply f (ρ := fun i => front (x i) (ρ i)) k
      (by rintro (_|j); exact join _ y; exact v j)
    intro i
    dsimp only
    rw [← ExactResources.lam (w i) (ξ i) (ρ i) a t (x i)]
    exact offered (w i).tm (h i) (vivid _ _)
  | gen t f =>
    intro p h
    let l i := (w i).ty.arg (p i)
    let x i := showBag (R i) (l i)
    have eq : (fun i => (w i).ty.code (l i) ((w i).ty.result (p i))) = p :=
      funext fun i => (w i).ty.eta _
    rw [← eq,b.poly]
    intro y
    apply f (ξ := fun i => front (x i) (ξ i)) (by rintro (_|j); exact join _ y; exact k j) v
    intro i
    dsimp only
    rw [← ExactResources.gen (w i) (ξ i) (ρ i) t (x i)]
    exact offered (w i).ty (h i) (vivid _ _)

theorem rawEntry (e : Tm) : transfers w e b.term b.term := by
  intro p l v
  have z := Classical.choice (inferInstance : Nonempty ι)
  exact (b.arrow l p).mp (untyped b e (R := fun i => Bag (w i).D) (ξ := fun _ => empty _ _)
    (ρ := fun _ => empty _ _) (fun _ _ j => False.elim (j z).choose_spec)
    (fun _ _ j => False.elim (j z).choose_spec) _ (fun i => ⟨0,v i⟩))

theorem rawCompare {e d} {p q : Terms w} (h : ∀ i, trace (w i) e d (p i) (q i)) :
    b.term p ↔ b.term q :=
  both (rawEntry b e) (rawEntry b d) h

end F17.FamilyTraces
