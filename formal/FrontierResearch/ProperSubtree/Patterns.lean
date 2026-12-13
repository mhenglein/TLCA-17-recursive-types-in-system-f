import FrontierResearch.Probes.Supply

/-! The raw tag reads a closed subtree even under binders. Its candidate
is still an independent choice. Track which inclusion is needed at each hole. -/
namespace F17.ProperSubtree
open Pure.Model Diagonal
open Tags (Can Assignment initial extendAt ap)

def below : Ty → List Ty
  | .var _ => []
  | .arr a b => a :: b :: (below a ++ below b)
  | .all b => b :: below b

theorem replaced {τ : Assign} (a d) (ne : a ≠ fill τ a d) :
    ∃ i, ((∃ j, a = Ty.var j) ∧ τ i = fill τ a d) ∨ τ i ∈ below (fill τ a d) := by
  induction a generalizing d with
  | var i =>
    by_cases e : i < d
    · exact False.elim (ne (by simp [fill,e]))
    exact ⟨i-d,.inl ⟨⟨i,rfl⟩,by simp [fill,e]⟩⟩
  | arr a b l r =>
    by_cases e : a = fill τ a d
    · obtain ⟨i,h⟩ := r d (fun u => ne (congr (congrArg Ty.arr e) u))
      exact ⟨i,.inr (by simp only [fill,below,List.mem_cons,List.mem_append]; grind)⟩
    obtain ⟨i,h⟩ := l d e
    exact ⟨i,.inr (by simp only [fill,below,List.mem_cons,List.mem_append]; grind)⟩
  | all b ih =>
    obtain ⟨i,h⟩ := ih (d+1) (fun e => ne (congrArg Ty.all e))
    exact ⟨i,.inr (List.mem_cons.mpr (h.imp_left And.right))⟩

/-- At least one assigned closed type occurs strictly below the root. -/
theorem inserted {n a τ} (l : legal τ) (v : ¬ ∃ i, a = Ty.var i)
    (e : fill τ a 0 = n) (h : a ≠ n) : ∃ i, (τ i).ok 0 ∧ τ i ∈ below n := by
  subst n
  obtain ⟨i,m⟩ := replaced a 0 h
  exact ⟨i,l i,m.resolve_left (fun k => v k.1)⟩

abbrev Scope := Bool → Ty → Prop

/-- Check every closed strict child, also inside a closed child.
The sign of an arrow domain reverses. -/
def covers (s : Scope) (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => ((a.ok 0 → s (!p) a) ∧ covers s (!p) a) ∧
      ((b.ok 0 → s p b) ∧ covers s p b)
  | .all b => (b.ok 0 → s p b) ∧ covers s p b

/-- W constrains assignments. V interprets the pattern and the literal. -/
structure Bridge (s : Scope) (W V : Policy) : Prop where
  pos : ∀ {t q}, s true t → W t q → ∀ x, holds V t initial x → q.holds x
  neg : ∀ {t q}, s false t → W t q → ∀ x, q.holds x → holds V t initial x

def root (s : Scope) (p : Bool) (a t : Ty) :=
  (∃ i, a = .var i) → t.ok 0 → s p t

theorem compareFill {s W V} (b : Bridge s W V) {τ} (l : legal τ)
    (a d σ x) (h : ∀ i, W (τ i) (σ (i+d))) :
    (root s true a (fill τ a d) → covers s true (fill τ a d) →
      holds V (fill τ a d) σ x → holds V a σ x) ∧
    (root s false a (fill τ a d) → covers s false (fill τ a d) →
      holds V a σ x → holds V (fill τ a d) σ x) := by
  induction a generalizing d σ x with
  | var i =>
    by_cases e : i < d
    · simp [fill,e]
    rw [fill,if_neg e,holds,fixed (l _) V σ initial]
    have w := h (i-d)
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at w
    exact ⟨fun z _ => b.pos (z ⟨i,rfl⟩ (l _)) w x,
      fun z _ => b.neg (z ⟨i,rfl⟩ (l _)) w x⟩
  | arr a c ha hc =>
    constructor
    · intro _ r f y cy uy
      exact (hc d σ _ h).1 (fun _ => r.2.1) r.2.2
        (f y cy ((ha d σ _ h).2 (fun _ => r.1.1) r.1.2 uy))
    · intro _ r f y cy uy
      exact (hc d σ _ h).2 (fun _ => r.2.1) r.2.2
        (f y cy ((ha d σ _ h).1 (fun _ => r.1.1) r.1.2 uy))
  | all a ih =>
    have g (q) : ∀ i, W (τ i) (extendAt 0 q σ (i+(d+1))) := fun i => h i
    constructor
    · intro _ r f j oj q w
      exact (ih (d+1) _ _ (g q)).1 (fun _ => r.1) r.2 (f j oj q w)
    · intro _ r f j oj q w
      exact (ih (d+1) _ _ (g q)).2 (fun _ => r.1) r.2 (f j oj q w)

theorem patternPasses {s W V} (b : Bridge s W V) {τ σ} (l : legal τ)
    (h : agrees W τ σ) {a t} (v : ¬ ∃ i, a = Ty.var i) (e : fill τ a 0 = t)
    (r : covers s true t) {x} (y : holds V t initial x) (o : t.ok 0) :
    holds V a σ x := by
  rw [fixed o V initial σ] at y
  subst t
  exact (compareFill b l a 0 σ x h).1 (fun z => False.elim (v z)) r y

end F17.ProperSubtree
