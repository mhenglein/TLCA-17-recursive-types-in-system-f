import FrontierResearch.BooleanPairing.Head.Probe

namespace F17.BooleanPairing.Head
open Pure.Model Diagonal ProperSubtree Unsafe.Example
open Tags (initial)
open FiniteSelectors (policy sel spine scope)

theorem freeT : FiniteSelectors.free [2] T := by
  simp only [FiniteSelectors.free,List.mem_singleton]
  rintro _ rfl
  decide

theorem atT (w) (q : Tags.Can) (p : q.holds w ∨ q.holds (pulse left) ∨ q.holds (pulse right)) :
    V w T q := ⟨FiniteSelectors.outside freeT _,fun _ => p⟩

theorem sameSpine (w s σ x) :
    holds (policy [2]) (spine s) σ x ↔ holds (V w) (spine s) σ x := by
  induction s generalizing x with
  | zero => exact Iff.rfl
  | succ s ih => simp only [spine,holds,ih]

theorem sameSelector (w s x) :
    (FiniteSelectors.Q [2] s).holds x ↔ holds (V w) (sel s) initial x := by
  rw [FiniteSelectors.original]
  constructor
  · intro p t o q h
    exact (sameSpine w s _ _).mp (p t o q h.1)
  intro p t o q h
  apply (sameSpine w s _ _).mpr
  by_cases e : t = T
  · subst t
    exact meet different ((FiniteSelectors.shape s).2.2 false |>.1 rfl)
      (p T o _ (atT w (extra q (pulse left)) (.inr (.inl (.inr rfl)))))
      (p T o _ (atT w (extra q (pulse right)) (.inr (.inr (.inr rfl)))))
  exact p t o q ⟨h,fun y => False.elim (e y)⟩

theorem coverage : covers (scope [2]) true T := by
  simp [T,H,Q,J,F,B,FiniteSpecialisation.a,Ty.liftAt,covers,Ty.ok,scope]
  <;> rfl

theorem complete {w} (p : holds (V w) T initial w) : accepts (V w) (V w) := by
  intro τ σ l h a
  have y : agrees (policy [2]) τ σ := fun j => (h j).1
  obtain ⟨z,b⟩ := FiniteSelectors.repair (sameSelector w)
  refine ⟨z l y a,?_⟩
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [fill,interp,holds] using (h i).2
  intro u
  exact .inl (patternPasses b l y v u coverage p ok)

theorem excludes {c r f} (p : holds (V (start T c)) T initial (start T c))
    (z : Has 0 [] r (Interaction.recursion T f)) : ¬ Algebra.Law T c r := by
  have a : ∀ q, V (start T c) (other T) q :=
    available (by decide) (differs T).2 _
  exact watch.criterion ok (a _) p (ProperSubtree.typed (complete p) (a Tags.tiny) z) watched (separates _)

end F17.BooleanPairing.Head
