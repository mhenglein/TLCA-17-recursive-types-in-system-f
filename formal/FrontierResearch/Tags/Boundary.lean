import FrontierResearch.Tags.Bound

namespace F17.Tags.Boundary
open Pure.Model

def onlyZero : World := fun i => i = 0
def carrier : Ty := .arr (.arr I (.var 0)) (.var 0)
def probe := point (test I)

theorem ok : holds codes onlyZero I initial probe := by
  intro i hi c u hu h
  change i = 0 at hi
  subst i
  have m : ¬ Fits (codes.get 0) [token 0] := fun e => e (token 0) (by simp)
  change holds codes onlyZero (.var 0) (extendAt 0 c initial)
    (ap (ap (point (.arr [token 0] (.arr [] .ground))) (codes.get 0)) u)
  rw [miss _ _ (codes.valid 0) m, apBot]
  exact basic _ _ _ _

theorem finId : Fin (fun x => x) :=
  fun _ a h => ⟨[a], by simpa [Fits] using h, fun _ k => k a (by simp)⟩

def observe (u : D) := ap (ap u (codes.get 1)) bot
def feed (k : D) := ap k probe

theorem obsFin : Fin observe := finAp (finAp finId (constFin _)) (constFin _)
theorem feedFin : Fin feed := finAp finId (constFin _)

theorem visible : observe probe ≠ bot := by
  have h : Fits (codes.get 1) [token 0] := by
    simp only [Fits,List.mem_singleton]; intro a e; subst a; exact Ent.refl
  change ap (ap (point (.arr [token 0] (.arr [] .ground))) (codes.get 1)) bot ≠ bot
  rw [supply _ _ (codes.valid 1) h, supply _ _ cb (by simp [Fits])]
  intro e
  have y : point .ground .ground := .refl
  rw [e] at y
  exact y

theorem counterexample :
    count carrier = 0 ∧ Closed (absD feed) ∧
    holds codes onlyZero carrier initial (absD feed) ∧
    ¬ holds codes allTags carrier initial (absD feed) := by
  refine ⟨rfl,closedAbs feedFin (fun _ h => closedAp h probe),?_,?_⟩
  · intro k hk p
    rw [eval feedFin hk]
    exact p probe (cp _) ok
  · intro h
    have ho := closedAbs obsFin (fun _ h => closedAp (closedAp h (codes.get 1)) bot)
    have pass : holds codes allTags (.arr I (.var 0)) initial (absD observe) := by
      intro u hu p
      rw [eval obsFin hu]
      exact p 1 trivial tiny bot cb (basic _ _ _ _)
    have bad := h (absD observe) ho pass
    rw [eval feedFin ho,feed,probe,eval obsFin (cp _)] at bad
    exact visible bad

end F17.Tags.Boundary
