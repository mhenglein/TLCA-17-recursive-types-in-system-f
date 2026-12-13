import FrontierResearch.Rectangles.Spine

namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (cb bot ap codes)

theorem one : receiver 1 (.arr (.var 0) (.var 0)) :=
  Or.inr (.take (.positive (by simp [sign])))

theorem twoInputs : receiver 2 (.arr (.var 0) (.arr (.var 0) (.var 0))) :=
  Or.inr (.take (.take (.positive (by simp [sign]))))

theorem inside : receiver 1 (.all (.arr (.var 1) (.arr (.arr (.var 1) (.var 0)) (.var 1)))) :=
  Or.inr (.enter (.take (.skip (by simp [sign]) (.positive (by simp [sign])))))

theorem church (m : Nat) :
    ¬ receiver m (.arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))) := by
  rintro (h|h)
  · simp [sign] at h
  · cases h with
    | positive s => simp [sign] at s
    | skip s _ => simp [sign] at s

/-- The pair of semantic functions that passed the two extremes
in C015 fails already with one extra pair. -/
theorem detects :
    ¬ holds (allow 1 first) I Instances.start Instances.probe := by
  intro h
  let W := allow 1 first
  let d := interp W endo Instances.start
  have e : ready d := complete firstOK endo (fun _ => readyLeast)
  let x := act Instances.probe (diag (codes.get 0))
  have test : holds W (.arr (.var 0) (.var 0)) (extendAt 0 d Instances.start) x := by
    apply atReceiver one e
    rintro c (rfl|m)
    · exact h 0 total ⟨by unfold three; decide,.inl firstOK.top⟩
    · exact h 0 c ⟨by unfold three; decide,.inr m⟩
  have gi : Closed identity := Tags.closedAbs Tags.Boundary.finId (fun _ h => h)
  have ri : d.holds (diag identity) := by
    intro y gy r
    rw [show act (diag identity) y = y from funext fun j => Tags.eval Tags.Boundary.finId (gy j)]
    exact r
  have bad : d.holds (act x (diag identity)) := test _ (fun _ => gi) ri
  have out : basePair (ap (ap (ap (ask bot) (codes.get 0)) identity) bot)
      (ap (ap (ap (ask hi) (codes.get 0)) identity) bot) :=
    bad (diag bot) (fun _ => cb) (Or.inl ⟨rfl,rfl⟩)
  rw [reads _ _ _ gi,reads _ _ _ gi,identity,Tags.eval Tags.Boundary.finId cb,
    Tags.eval Tags.Boundary.finId (show Closed hi from Tags.cp _),Tags.apBot,
    hiAp cb] at out
  exact out.elim (fun z => different z.2) (fun z => different z.1.symm)

end F17.Rectangles
