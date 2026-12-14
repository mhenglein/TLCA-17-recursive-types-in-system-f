import FrontierResearch.RigidAnswer.Principal

/-! Use the bound at every proper closed subtree, independently of
its sign in the carrier. Equality only on closed graphs suffices. -/
namespace F17.RigidAnswer.Bounds
open Pure.Model Diagonal
open Tags (Can ap bot cb cp closedAp initial extendAt)
open ProperSubtree (below add accepts)
open Instances (uniform)

def components (n : Ty) :=
  ∀ t ∈ below n, t.ok 0 → uniform t ∧ check true t ∧ check false t

theorem smaller {t n} (h : t ∈ below n) : sizeOf t < sizeOf n := by
  induction n with
  | var i => cases h
  | arr a b l r =>
    simp only [below,List.mem_cons,List.mem_append] at h
    simp only [Ty.arr.sizeOf_spec]
    rcases h with rfl|rfl|v|v
    · omega
    · omega
    · have := l v; omega
    · have := r v; omega
  | all a ih =>
    simp only [below,List.mem_cons] at h
    simp only [Ty.all.sizeOf_spec]
    rcases h with rfl|v
    · omega
    have := ih v; omega

theorem descendants {t n} (h : t ∈ below n) : below t ⊆ below n := by
  induction n with
  | var i => cases h
  | arr a b l r =>
    simp only [below,List.mem_cons,List.mem_append] at h
    intro u v
    simp only [below,List.mem_cons,List.mem_append]
    rcases h with rfl|rfl|y|y
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr v))
    · exact .inr (.inr (.inl (l y v)))
    · exact .inr (.inr (.inr (r y v)))
  | all a ih =>
    simp only [below,List.mem_cons] at h
    intro u v
    rw [below,List.mem_cons]
    rcases h with rfl|y
    · exact .inr v
    exact .inr (ih y v)

abbrev base (n : Ty) := policy (below n)
def realizes (n : Ty) (V : Policy) :=
  ∀ t ∈ below n, t.ok 0 → ∀ x, Closed x →
    (holds V t initial x ↔ (within (bound (below n) t)).holds x)

theorem free (n q) : base n n q := fun m => False.elim (Nat.lt_irrefl _ (smaller m))

theorem original {n} (s : components n) : realizes n (base n) :=
  fun t m o _ cx => exactAt (s t m o).1 _ cx

theorem guarded {n w} (s : components n) (e : w ≠ Fibre.hi) :
    realizes n (add (base n) n w) := by
  intro t m o x cx
  have h := ProperSubtree.move (free n) e t initial x
  exact Iff.trans ⟨h.2 (s t m o).2.2,h.1 (s t m o).2.1⟩ (original s t m o x cx)

theorem compare {n V τ} (s : realizes n V) (l : legal τ)
    (a d σ x) (cx : Closed x) (h : ∀ i, base n (τ i) (σ (i+d)))
    (z : (∃ i, a = Ty.var i) → fill τ a d ∈ below n)
    (m : below (fill τ a d) ⊆ below n) :
    holds V (fill τ a d) σ x ↔ holds V a σ x := by
  induction a generalizing d σ x with
  | var i =>
    by_cases e : i < d
    · simp [fill,e]
    rw [fill,if_neg e,holds,fixed (l _) V σ initial]
    have y := z ⟨i,rfl⟩
    rw [fill,if_neg e] at y
    have w := h (i-d)
    rw [Nat.sub_add_cancel (Nat.le_of_not_lt e)] at w
    exact (s _ y (l _) x cx).trans (w y x cx).symm
  | arr a b u v =>
    rw [fill,below] at m
    rw [fill,holds,holds]
    refine forall_congr' fun g => forall_congr' fun cg => imp_congr
      (u d σ g cg h (fun _ => m (by simp)) ?_)
      (v d σ _ (closedAp cx _) h (fun _ => m (by simp)) ?_)
    · exact fun {_} p => m (by simp [p])
    · exact fun {_} p => m (by simp [p])
  | all b ih =>
    rw [fill,below] at m
    rw [fill,holds,holds]
    exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun q =>
      forall_congr' fun _ => ih (d+1) (extendAt 0 q σ) _ (closedAp cx _) (fun j => h j)
        (fun _ => m (by simp)) (fun {_} p => m (by simp [p]))

theorem accept {n V} (s : realizes n V) : accepts (base n) V := by
  intro τ σ l h a m x cx
  exact (compare s l a 0 σ x cx h (fun _ => m) (descendants m)).symm.trans
    (by rw [fixed (filledClosed l _ _) V σ initial]; exact s _ m (filledClosed l _ _) x cx)

theorem complete {n w} (o : Ty.ok 0 n) (s : components n) (e : w ≠ Fibre.hi)
    (cw : Closed w) (p : holds (add (base n) n w) n initial w) :
    accepts (add (base n) n w) (add (base n) n w) := by
  intro τ σ l h a
  have k := guarded s e
  have u : Diagonal.agrees (base n) τ σ := fun i => (h i).1
  refine ⟨accept k l u a,?_⟩
  by_cases r : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := r
    exact (h i).2
  intro y
  left
  apply (compare k l a 0 σ w cw u (fun j => False.elim (r j)) (by rw [y]; exact fun _ p => p)).mp
  rw [y,fixed o _ σ initial]
  exact p

theorem noRule {n c r a f} (o : Ty.ok 0 n) (g : check true n) (s : components n)
    (p : Has 0 [] c (.arr a n)) (v : Has 0 [] r (Interaction.recursion n f)) :
    ¬ Algebra.Law n c r := by
  let q := within (bound (below n) (other n))
  have u : base n (other n) q := fun _ _ _ => Iff.rfl
  have e := Diagonal.distinct p
  have w : holds (add (base n) n (start n c)) n initial (start n c) := by
    apply (ProperSubtree.move (free n) e n initial _).1 g
    rw [fixed o _ initial (fun _ => q)]
    exact ProperSubtree.typed (accept (original s)) u p bot cb (basic _ _ _)
  have z : add (base n) n (start n c) (other n) q :=
    ⟨u,fun y => False.elim ((differs n).2 y)⟩
  have y := ProperSubtree.typed (complete o s e (closedAp (closedRaw _ _) _) w) z v
  obtain ⟨t,b,m⟩ := ProperSubtree.spare (n :: below n)
  rw [List.mem_cons,not_or] at m
  have k : ∀ q, base n t q := fun _ d => False.elim (m.2 d)
  exact fun h => noFix (ProperSubtree.accessible o b m.1 k w y) (ProperSubtree.equation o h t)

end F17.RigidAnswer.Bounds
