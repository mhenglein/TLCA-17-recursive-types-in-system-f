import FrontierResearch.CarrierAmplification.Deletion

/-! A finite list of actual operations of any finite arities
preserves one proper choice. No size bound on their graphs. -/
namespace F17.CarrierAmplification
open Pure.Model Diagonal
open Tags (Can extendAt next initial ap cb cp bot)
open Instances (sign)

/-- k → ... → k, also allowing arity zero. -/
def operation (k : Nat) : Ty → Prop
  | .var i => i = k
  | .arr a b => a = .var k ∧ operation k b
  | .all _ => False

def domains (k : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => (operation k a ∨ sign false k a) ∧ domains k b
  | .all b => domains (k+1) b

variable {W : Policy}

theorem applySmall {t k xs x σ} (o : operation k t) (g : generated xs x)
    (a : holds W t (extendAt k dark σ) x) :
    holds W t (extendAt k (small xs) σ) x := by
  induction t generalizing x with
  | var i =>
    have e : i = k := o
    subst i
    simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at a ⊢
    exact ⟨a,g⟩
  | arr s t _ ih =>
    obtain ⟨rfl,u⟩ := o
    intro y hy v
    simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at v
    exact ih u (smallAp g v.2) (a y hy (by simpa [holds,extendAt] using v.1))
  | all => contradiction

/-- Follow one failure all the way to its result. The same list
works under every enlargement of the list of generators. -/
theorem keep {t k σ y} (g : domains k t) (h : ¬ holds W t (extendAt k dark σ) y) :
    ∃ us : List D, ∀ xs : List D, us ⊆ xs → ¬ holds W t (extendAt k (small xs) σ) y := by
  induction t generalizing k σ y with
  | var i =>
    refine ⟨[],fun xs _ u => h ?_⟩
    by_cases e : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at u ⊢
      exact u.1
    · simpa [holds,extendAt,e] using u
  | arr a b _ ih =>
    have k' : ∃ x, Closed x ∧ holds W a (extendAt k dark σ) x ∧
        ¬ holds W b (extendAt k dark σ) (ap y x) := by
      apply Classical.byContradiction
      intro bad
      exact h (fun x v t => Classical.byContradiction (fun z => bad ⟨x,v,t,z⟩))
    obtain ⟨x,v,u,z⟩ := k'
    obtain ⟨us,s⟩ := ih g.2 z
    refine ⟨x::us,fun xs m p => s xs (fun _ e => m (List.mem_cons_of_mem _ e)) (p _ v ?_)⟩
    rcases g.1 with o|neg
    · exact applySmall o (seed (m List.mem_cons_self)) u
    · exact (vary (c := small xs) (fun _ r => r.1) a σ k x).2 neg u
  | all b ih =>
    have k' : ∃ i : Ty, i.ok 0 ∧ ∃ q, W i q ∧
        ¬ holds W b (extendAt 0 q (extendAt k dark σ)) (ap y (code i)) := by
      apply Classical.byContradiction
      intro bad
      exact h (fun i o q p => Classical.byContradiction (fun z => bad ⟨i,o,q,p,z⟩))
    obtain ⟨i,o,q,p,z⟩ := k'
    rw [← next] at z
    obtain ⟨us,s⟩ := ih g z
    refine ⟨us,fun xs m u => s xs m ?_⟩
    rw [next]
    exact u i o q p

theorem extraAllowed {x : D} (hx : Closed x) (z : ¬ dark.holds x) :
    ¬ same (extra dark x) dark :=
  fun h => z ((h x hx).mp (Or.inr rfl))

theorem restore {t y σ}
    (g : safe 0 t ∨ domains 0 t)
    (u : ∀ q, ¬ same q dark → holds W t (extendAt 0 q σ) y) :
    holds W t (extendAt 0 dark σ) y := by
  rcases g with s|d
  · have e : code vv ≠ code I := fun h =>
      (show vv ≠ I by decide) ((hit _ _).mp (h.symm ▸ (show code I (key I) from Ent.refl)))
    exact meet e s (u _ (extraAllowed (cp _) (fun h => h.1 Ent.refl)))
      (u _ (extraAllowed (cp _) (fun h => h.2 Ent.refl)))
  · apply Classical.byContradiction
    intro z
    obtain ⟨xs,h⟩ := keep d z
    exact h xs (fun _ i => i) (u _ (diagonal xs))

end F17.CarrierAmplification
