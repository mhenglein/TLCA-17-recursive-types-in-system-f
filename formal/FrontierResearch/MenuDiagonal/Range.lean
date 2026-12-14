import FrontierResearch.MenuDiagonal.Omission

/-! The input set can contain every closed graph, for a = O.
The output may depend on the trial value w. -/
namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (ap absD bot cb closedAbs closedAp constFin eval)
open Tags.Boundary (finId)

def constOut (f : D) :=
  absD fun w => absD fun z => absD fun _ => run f w z

theorem constOutClosed {f} (h : Closed f) : Closed (constOut f) := by
  apply closedAbs
  · exact fun w u => runFin f finId (constFin (hull (dom u))) w (cod (cod u))
  intro w _
  apply closedAbs
  · exact fun z u => runFin f (constFin _) finId z (cod u)
  exact fun _ _ => closedAbs (constFin _) (fun _ _ => closedAp (closedAp h _) _)

theorem evaluate {f w z v} (i : Closed w) (j : Closed z) (k : Closed v) :
    ap (run (constOut f) w z) v = run f w z := by
  have l : Tags.Fin (fun w => absD fun z => absD fun _ => run f w z) :=
    fun w u => runFin f finId (constFin (hull (dom u))) w (cod (cod u))
  have m : Tags.Fin (fun z => absD fun _ => run f w z) :=
    fun z u => runFin f (constFin w) finId z (cod u)
  rw [run,constOut,eval l i,eval m j,eval (constFin _) k]

variable {W : Policy} {n a c : Ty} {e d : Tm} {f : D}
  (h : Embeds 0 (T n) n e d) (m : menu W e d)
  (o : c.ok 0) (k : separates W c)
include h m o k

theorem escape (r : a.ok 0) (v : Closed f)
    (z : ∀ x, Closed x → ¬ J W n x → ∀ y, Closed y → covers W a y → J W n (run f x y)) :
    ∃ x, Closed x ∧ J W n x ∧ ∀ y, Closed y → covers W a y → x ≠ run f x y := by
  have support : ∀ x, Closed x → ¬ J W n x → supportedAt W n a vv (constOut f) bot x := by
    intro x u t y g s
    refine ⟨Tags.tiny,free m _,?_,?_⟩
    · intro i q _
      rw [evaluate u g q]
      exact z x u t y g s
    intro i _ _ _ a _ _
    simp only [run,Tags.apBot]
    exact Tags.tiny.base
  obtain ⟨u,t,w⟩ := simultaneous h m o k r validVV (constOutClosed v) cb support
  refine ⟨_,u,t,fun y g s => ?_⟩
  obtain ⟨q,_,b⟩ := w y g s
  simpa only [evaluate u g cb] using b _ cb q.base

theorem outside (r : a.ok 0) (v : Closed f)
    (z : ∀ y, Closed y → covers W a y → J W n (ap f y)) :
    ∃ x, Closed x ∧ J W n x ∧ ∀ y, Closed y → covers W a y → x ≠ ap f y := by
  have t : ∀ x y, Closed x → run (absD fun _ => f) x y = ap f y := by
    intro x y u
    rw [run,eval (constFin _) u]
  obtain ⟨x,u,p,a⟩ := escape h m o k r
    (closedAbs (constFin _) fun _ _ => v) (by
      intro x u _ y g s
      rw [t _ _ u]
      exact z _ g s)
  exact ⟨x,u,p,fun y g s => by simpa only [t x y u] using a y g s⟩

end F17.MenuDiagonal
