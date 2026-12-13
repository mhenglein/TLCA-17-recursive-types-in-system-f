import FrontierResearch.Rectangles.Typing
import FrontierResearch.Rectangles.Examples

namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tm

/-- Both equations give the same descent. No list or numeric bound
appears in either conclusion. -/
theorem maps {n t c d} (h : Embeds n (P t) t c d) : bad 0 n [] c ∨ bad 0 n [] d := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,us,p,q⟩ := ((checked h.code (fun b => no (.inl b))).both
    (checked h.decode (fun b => no (.inr b)))).witness
  exact noCode (validTests m us) (complete (entriesOK m us) t (fun _ => readyLeast))
    p (Instances.reflect q h.left)

theorem programs {n t c r} (hc : Has n [] c (.arr (P t) t))
    (hr : Has n [] r (RType t)) (h : Algebra.Law t c r) :
    bad 0 n [] c ∨ bad 0 n [] r := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,us,p,q⟩ := ((checked hc (fun b => no (.inl b))).both
    (checked hr (fun b => no (.inr b)))).witness
  exact noCode (validTests m us) (complete (entriesOK m us) t (fun _ => readyLeast))
    p (Algebra.reflect (validTests m us) q h)

/-- ΛA. λf : ∀B. B → B. f[A → A]. This term is closed, and the
argument contains a locally bound type variable. -/
def localArrow := gen (lam I (inst (var 0) endo))

theorem localControl :
    Has 0 [] localArrow (.all (.arr I (.arr endo endo))) ∧
    Algebra.exception 0 localArrow ∧ ¬ bad 0 0 [] localArrow := by
  have v : Ty.ok 1 endo := ⟨Nat.zero_lt_succ _,Nat.zero_lt_succ _⟩
  refine ⟨.gen (.lam (by simp [I,Ty.ok]) ?_),?_,?_⟩
  · exact Has.inst (b := .arr (.var 0) (.var 0)) (.var rfl) v
  · apply Or.inr
    refine ⟨(fun _ h => by cases h),?_⟩
    intro t _ h
    cases t with
    | var i => simp [Instances.raiseBy,Ty.liftAt,endo] at h
    | all t => simp [Instances.raiseBy,Ty.liftAt,endo] at h
    | arr a b => cases a <;> simp [Instances.raiseBy,Ty.liftAt,endo] at h
  · change ¬ (False ∨ ∃ b, Has 1 [I] (.var 0) (.all b) ∧ ¬ supported 1 endo b)
    rintro (z|⟨b,h,no⟩)
    · exact z
    cases h with
    | var a =>
      simp [I] at a
      subst b
      exact no (.inr (.inr ⟨1,one⟩))

end F17.Rectangles
