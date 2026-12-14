import FrontierResearch.ReplyRange.Witness

/-! A fixed final map from the earlier answer predicate still suffices. -/
namespace F17.ReplyRange
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin finAp eval absEq eta
  closedVal finVal fixed change extendAt)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (low name add seed large)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Layered (constant constClosed readAt diagonal diagClosed diagFin)

theorem omitted {t : Ty} {b} (c : Closed b)
    (e : ∀ y, Closed y → (name t).holds y → (name (large t)).holds (ap b y)) :
    ∃ z, Closed z ∧ (name (large t)).holds z ∧
      ∀ y, Closed y → (name t).holds y → ap b y ≠ z := by
  have f : Tags.Fin (ap b) := finAp (constFin b) finId
  let z := absD (diagonal (ap b))
  have p : (name (large t)).holds z := by
    intro x cx px
    unfold z
    rw [eval (diagFin f) cx]
    exact Diagonal.builds (e x cx px x cx px)
  refine ⟨z,diagClosed f (fun _ _ => closedAp c _),p,?_⟩
  intro y cy py eq
  apply Diagonal.noFix (p _ cy py)
  exact (eval (diagFin f) cy).trans (by unfold diagonal; rw [eq])

/-- Only range containment on passing constants is needed. The source
of the argument of b may use the whole package, any number of times. -/
theorem bounded {t : Ty} {b v} (c : Closed b)
    (e : ∀ y, Closed y → (name t).holds y → (name (large t)).holds (ap b y))
    (image : ∀ z, Closed z → (name (large t)).holds z →
      ∃ y, Closed y ∧ (name t).holds y ∧ ap v (constant z) = ap b y) :
    v ≠ Layered.read := by
  intro h
  obtain ⟨z,cz,pz,miss⟩ := omitted c e
  obtain ⟨y,cy,py,eq⟩ := image _ cz pz
  rw [h,readAt cz] at eq
  exact miss _ cy py eq.symm

/-- At the original context this applies to every well-typed body b u.
Under q,l',b,a,... the index of b is 2. -/
theorem headed {d B Z π ζ s u}
    (v : Layered.Good (add (name (large d)) (add Z (add B (add (name d) π)))) Layered.ΓD ζ s)
    (p : Has 4 (Q a :: Layered.ΓD) u (.var 3)) :
    Tags.val (.lam (Q a) (.app (.var 2) u)) ζ s ≠ Layered.read := by
  apply bounded (t := d) (v.r 1) (v.p 1 (.arr (.var 3) a) rfl)
  intro z cz pz
  have r := v.tm (Q a) (constClosed cz) (Layered.constPass pz _)
  refine ⟨_,closedVal _ r.g r.r,r.get 4 _ _ p,?_⟩
  rw [arg _ _ _ _ (constClosed cz)]
  rfl

end F17.ReplyRange
