import FrontierResearch.HiddenChoices.Trial

namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Growth (letter allowedLetter)
open FiniteSpecialisation.Relative
open Tags (bot)

variable {W : Policy} {n : Ty} {x : Row} {s t u : Palette}

theorem completeAt (h : complete t (replyAt s x)) : s = t :=
  samePaint fun r => (bitAt s x r).symm.trans (h.2.1 r)

theorem detectsAll (b : ∀ r, s r → Accepts s u (ask x r))
    (v : complete s (replyAt s x)) : contains s u := by
  intro r p
  have g : ask x r guard = done := (sameBox ((guardAt s x r).symm.trans v.1)).2
  exact detected (b r p) g ((auxAt s x r).symm.trans (v.2.2 r p))

theorem survives (a : W (letter 2) hidden)
    (c : ∀ q, W (letter 1) q → atTrial q) (d : ¬ W (letter 1) (allOf s)) :
    holds W (T n) initial (trial s) := by
  intro i _ q w x g h
  rw [runTrial _ _ g]
  split
  next e =>
    subst i
    rcases c q w with rfl|⟨v,_,rfl⟩|⟨t,u,m,rfl⟩
    · trivial
    · exact Or.inr (harmless _ _)
    obtain ⟨y,z⟩ := (harmless s x).2
    refine ⟨fun j => False.elim (wrapSafe _ (z ▸ j)),fun j => False.elim
      (different _ (z.symm.trans j)),?_⟩
    intro p
    have e := completeAt p
    subst t
    have b : ∀ r, s r → Accepts s u (ask x r) := by
      intro r v
      apply h _ (allowedLetter 2) hidden a _ gateGood _ _ (entryGood r) (admitted v)
        _ goodBot (basic _ _ _)
      intro y k l
      rw [weaken,weaken]
      exact gateHidden _ _ _ k l
    have e : u = s := funext fun r => propext ⟨m r,detectsAll b p r⟩
    subst u; exact d w
  exact q.base

theorem fails (o : n.ok 0) (w : free W) (k : ∀ q, W (letter 2) q → atHidden q)
    (v : W (letter 1) (allOf s)) : ¬ holds W (T n) initial (trial s) := by
  intro h
  have b := h _ (allowedLetter 1) _ v handler goodHandler (passes o w k)
  rw [runTrial _ _ goodHandler,if_pos rfl] at b
  exact b.alarm (fullAlarm s)

end F17.HiddenChoices
