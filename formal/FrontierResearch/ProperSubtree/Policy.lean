import FrontierResearch.ProperSubtree.Patterns

/-! Type c under W, then add a restriction at N. Negative binders of N
only need to recover tests lost at N. The component policy never changes. -/
namespace F17.ProperSubtree
open Pure.Model Diagonal
open Tags (Can initial ap cb bot)
open Fibre (hi)

def add (W : Policy) (n : Ty) (w : D) : Policy :=
  fun t q => W t q ∧ guard n w t q

theorem move {W : Policy} {n w} (u : ∀ q, W n q) (e : w ≠ hi) (t σ x) :
    (check true t → holds W t σ x → holds (add W n w) t σ x) ∧
    (check false t → holds (add W n w) t σ x → holds W t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ y => y,fun _ y => y⟩
  | arr a b l r =>
    constructor
    · intro k f y z v
      exact (r _ _).1 k.2 (f y z ((l _ _).2 k.1 v))
    · intro k f y z v
      exact (r _ _).2 k.2 (f y z ((l _ _).1 k.1 v))
  | all b ih =>
    constructor
    · intro k f i o q v
      exact (ih _ _).1 k.2 (f i o q v.1)
    · intro k f i o q v
      apply (ih _ _).2 k.2
      by_cases a : i = n
      · subst i
        exact meet e (k.1 rfl)
          (f n o _ ⟨u _,fun _ => .inl (.inr rfl)⟩)
          (f n o _ ⟨u _,fun _ => .inr (.inr rfl)⟩)
      exact f i o q ⟨v,fun j => False.elim (a j)⟩

/-- Assignments obey W. The candidate of each actual instantiation,
computed using V, must be allowed by W at the structural tag. -/
def accepts (W V : Policy) :=
  ∀ {τ σ}, legal τ → agrees W τ σ → ∀ a, W (fill τ a 0) (interp V a σ)

structure Ready (s : Scope) (W : Policy) (n : Ty) : Prop where
  cover : covers s true n
  unrestricted : ∀ q, W n q
  defaultTag : ∃ q, W (other n) q
  before : accepts W W
  after : ∀ w, w ≠ hi → accepts W (add W n w) ∧ Bridge s W (add W n w)

theorem typed {W n m t q} (k : accepts W W) (y : W (other n) q)
    (p : Has 0 [] m t) : holds W t (fun _ => q) (raw n m) := by
  let bad : Sites := fun _ _ => False
  have u : permits W bad := fun l h _ f => f _ (filledClosed l _ _) _ (k l h _)
  have none (a : Tm) (i Γ) : ¬ contains bad i Γ a := by
    induction a generalizing i Γ <;> simp_all [contains,bad]
  exact typing u p (none _ _ _) (legalBase n) (fun _ => y)
    Stream.Raw.valid (by intro i a e; simp at e)

theorem Ready.constructorPasses {s W n c a} (r : Ready s W n) (o : n.ok 0)
    (g : check true n) (p : Has 0 [] c (.arr a n)) :
    holds (add W n (start n c)) n initial (start n c) := by
  obtain ⟨q,y⟩ := r.defaultTag
  apply (move r.unrestricted (distinct p) n initial _).1 g
  rw [fixed o W initial (fun _ => q)]
  exact typed r.before y p bot cb (basic _ _ _)

/-- The disjunction at N holds even when the pattern has holes.
For a variable use its own guard, without any comparison at N. -/
theorem Ready.complete {s W n w} (r : Ready s W n) (o : n.ok 0) (e : w ≠ hi)
    (p : holds (add W n w) n initial w) : accepts (add W n w) (add W n w) := by
  intro τ σ l h a
  have y : agrees W τ σ := fun j => (h j).1
  obtain ⟨ok,b⟩ := r.after w e
  refine ⟨ok l y a,?_⟩
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [fill,interp,holds] using (h i).2
  intro u
  exact .inl (patternPasses b l y v u r.cover p o)

end F17.ProperSubtree
