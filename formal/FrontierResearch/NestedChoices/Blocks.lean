import FrontierResearch.NestedChoices.Codes

/-! An outer fixed environment and a prefix of n arbitrary
predicates. Positive quantification starts a block. A subterm
independent of the prefix may start a new block. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open ExactResources (Counts naturals counted)
variable {n : Nat} {s t : Ty} {d : Bool}

inductive Prefix (σ : Assignment forest) : Nat → Assignment forest → Prop where
  | nil : Prefix σ 0 σ
  | more {n τ} (P) : Prefix σ n τ → Prefix σ (n+1) (front P τ)

def works (n : Nat) (d : Bool) (t : Ty) (σ : Assignment forest) :=
  limited (fun p q => ∀ τ, Prefix σ n τ →
    into d (interp (policy p) t τ) (interp (policy (combine p q)) t τ))

def uniform (n : Nat) (d : Bool) (t : Ty) := ∀ σ, works n d t σ

theorem varOk (n d k) : uniform n d (.var k) := by
  intro σ
  refine ⟨fun _ _ => True,fun _ _ _ τ _ => ?_⟩
  cases d <;> exact same _ _

theorem weaken (h : uniform n d t) : uniform (n+1) d (t.liftAt 0) := by
  intro σ
  obtain ⟨c,r⟩ := h σ
  refine ⟨c,fun p q e τ u => ?_⟩
  cases u with
  | more _ m =>
    rw [front,weak,weak]
    exact r p q e _ m

theorem arrow (h : uniform n (!d) s) (k : uniform n d t) : uniform n d (.arr s t) := by
  intro σ
  obtain ⟨c,r⟩ := both (h σ) (k σ)
  refine ⟨c,fun p q e τ u => ?_⟩
  obtain ⟨x,y⟩ := r p q e
  cases d <;> exact variance (w := forest) (x τ u) (y τ u)

theorem negative (h : uniform (n+1) false t) : uniform n false (.all t) := by
  intro σ
  obtain ⟨c,r⟩ := h σ
  refine ⟨c,fun p q e τ u i _ z x L P o v => ?_⟩
  exact r p q e _ (.more P u) _ (below i) _ (x L P ((combined p q).left _ _ o) v)

theorem positive (h : uniform 1 true t) : uniform 0 true (.all t) := by
  intro σ
  obtain ⟨c,r⟩ := both (h σ) (observed (fun p => interp (policy p) (.all t) σ))
  refine ⟨c,fun p q e τ u i _ z x L P o v => ?_⟩
  cases u
  rcases (combined p q).split _ _ o with a|a
  · exact (r p q e).1 _ (.more P .nil) i (below _) _ (x L P a v)
  have y : interp (policy q) (.all t) σ i z := (r p q e).2 ▸ x
  rw [show combine p q = combine q p from by
    simp only [combine]; exact Prod.ext (funext fun _ => propext or_comm)
      (funext fun _ => propext or_comm)]
  exact (r q p e.symm).1 _ (.more P .nil) i (below _) _ (y L P a v)

theorem readerPos (h : uniform n true t) : uniform n true (P t) := by
  intro σ
  obtain ⟨c,r⟩ := h σ
  refine ⟨c,fun p q e τ u => ?_⟩
  have m (k) : interp (policy k) (P t) τ =
      payload (policy k) (interp (policy k) t τ) := by
    unfold P payload
    simp only [interp,front,weak]
    rfl
  rw [m,m]
  intro i _ z x L X a v
  obtain ⟨Q,b,f⟩ := dominates p (combine p q) L X a
  exact variance (w := forest) (P := Q) (P' := X) (fun j _ => f j)
    (r p q e τ u) i (below _) _ (x L Q b v)

end F17.NestedChoices
