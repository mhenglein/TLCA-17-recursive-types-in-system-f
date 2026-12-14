import FrontierResearch.HiddenChoices.Handler

namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code key hit)
open Tags (ap bot)
open Growth (letter)
open FiniteSpecialisation.Relative

variable {W : Policy} {n : Ty} {q : Can} {s : Palette} {i : Ty} {j f p : Row}

theorem guardCase (a : good j) (b : good f) (c : good p) :
    invoke handler i j f p guard = bot ∨
    (invoke handler i j f p guard = done ∧ i = letter 2 ∧ detects j ∧ mark src (ap (f guard) bot)) := by
  rw [formula _ a b c,guard,reply,if_pos rfl]
  by_cases u : activeAt (code i) (j guard) (f guard)
  · right
    exact ⟨guardOn u,(hit _ _).mp u.1,by simpa [detects,act] using u.2.1,u.2.2⟩
  exact Or.inl (guardOff u)

theorem matchesTrial (o : n.ok 0) (w : free W) (k : W (letter 2) q → atHidden q)
    (m : W i q) (a : good j) (u : maps W n q j) (b : good f) (v : related q f s s)
    (c : good p) : Accepts s s (invoke handler i j f p) := by
  rcases guardCase (i:=i) a b c with e|⟨e,rfl,g,z⟩
  · refine ⟨fun h => False.elim (noMark _ (e ▸ h)),
      fun h => (doneBot (h.symm.trans e)).elim,
      fun h => alarmBot (h.1.symm.trans e)⟩
  have h := unique o w (k m) a u g
  subst q
  obtain ⟨r,l⟩ := allPins v z
  refine ⟨fun y => False.elim (doneSafe (e ▸ y)),?_,
    fun y => different _ (y.1.symm.trans e)⟩
  intro _
  constructor
  · intro t
    simp only [formula _ a b c,aux,reply,if_neg (other t)]
    exact r t
  rw [formula _ a b c]
  exact copies l

theorem passes (o : n.ok 0) (w : free W) (k : ∀ q, W (letter 2) q → atHidden q) :
    holds W (RAlg (n.liftAt 0) a) (extendAt 0 (allOf s) initial) handler := by
  intro i _ q m j cj gj f cf gf p cp _
  apply matchesTrial o w (k q) m cj _ cf gf cp
  intro x c h
  have v := gj x c h
  rwa [weaken,weaken] at v

end F17.HiddenChoices
