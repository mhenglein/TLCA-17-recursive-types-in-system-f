import FrontierResearch.HLevels.Question

/-! For every decoder, its observation at every answer missing a
particular literal must already fail, on one fixed H graph. -/
namespace F17.HLevels.Experiment
open Pure.Model Diagonal
open Tags (ap bot cb cp initial closedAp)
open Probes (width limit)
open PositiveRequests (one)
open CarrierAmplification (exceptAt invoke)
open LimitChoices.Iteration (M wrap)
open FiniteSpecialisation.Relative (T)

def literal (t : Ty) : Sites := fun x _ => x = next t

theorem permitted (n t) : permits (restrict n t) (literal t) := by
  intro a b τ σ f l h miss k
  apply k _ (filledClosed l _ _) _
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    exact h i
  intro eq
  have r : Diagonal.rigid (next t) :=
    Diagonal.unique ⟨(Probes.shape _).2.1,(Probes.shape _).2.2.1⟩
  exact False.elim (miss (r a ⟨v,τ,l,eq⟩))

theorem read {t n d N} (hd : Has 0 [] d (.arr N (T N)))
    (avoid : ¬ contains (literal t) 0 [] d) :
    holds (restrict n t) (.arr N (T N)) initial (raw I d) :=
  typing (permitted n t) hd avoid (legalBase I) (fun _ => allowed (i := vv) (Nat.zero_le _) _)
    Stream.Raw.valid (by intro i t h; simp at h)

def observe (t : Ty) (x : D) := ap (ap x (code t)) ExactStep.step

theorem distinguish {t N : Ty} (o : t.ok 0) (u : 1 ≤ width t) (on : N.ok 0)
    {x} (p : holds (restrict (leading N) t) (T N) initial x) :
    observe t x ≠ observe t question := by
  have k : (exceptAt (next t) send bot).holds (observe t x) := by
    apply p t o _ (allowed (Nat.le_refl _) _) ExactStep.step ExactStep.closedStep
    intro i _ q s f cf hf v cv _ z cz _
    rw [ExactStep.run (show Closed (code i) from cp _) cf cv cz]
    intro eq
    obtain ⟨e,rfl,_,_⟩ := ExactStep.fields eq
    have same := PredicateChoices.inject e
    subst i
    rcases s rfl with rfl|rfl
    · have g := hf _ (show Closed (code (pin (leading N) vv)) from cp _) (Or.inr rfl)
      rw [weaken,weaken,sendAt _ _ (.inl rfl)] at g
      exact pulseBad validVV (allowed (t := t) (i := vv) (Nat.zero_le _) _) on g
    · have g := hf _ (show Closed (code (pin (leading N) I)) from cp _) (Or.inr rfl)
      rw [weaken,weaken,sendAt _ _ (.inr rfl)] at g
      exact pulseBad (show I.ok 0 by simp [Ty.ok,I]) (allowed (t := t) (i := I) u _) on g
  intro h
  rw [h,observe,ask t ExactStep.closedStep,invoke,ExactStep.run
    (show Closed (code (next t)) from cp _) sendClosed cb cb] at k
  exact k rfl

theorem miss {t N : Ty} (o : t.ok 0) (u : 1 ≤ width t) (on : N.ok 0)
    {d} (hd : Has 0 [] d (.arr N (T N))) (avoid : ¬ contains (literal t) 0 [] d)
    {x} (cx : Closed x) (h : holds (restrict (leading N) t) N initial x) :
    observe t (ap (raw I d) x) ≠ observe t question :=
  distinguish o u on (read hd avoid x cx h)

/-- The very same graph must cross every one of these tests at N.
Only the type arguments in d matter. No bound on e appears. -/
theorem necessary {N e d} (split : Embeds 0 (T N) N e d) :
    holds full N initial (ap (raw I e) question) ∧
    ∀ t : Ty, t.ok 0 → 1 ≤ width t → ¬ contains (literal t) 0 [] d →
    ¬ holds (restrict (leading N) t) N initial (ap (raw I e) question) := by
  refine ⟨normal split.code I _ closed (passes _ _),?_⟩
  intro t o u avoid h
  exact miss o u split.target split.decode avoid (closedAp (closedRaw _ _) _) h
    (congrArg (observe t) (CarrierAmplification.inverse split I closed))

theorem fails {t : Ty} (o : t.ok 0) (u : 1 ≤ width t)
    {d} (hd : Has 0 [] d (.arr M (T M))) (avoid : ¬ contains (literal t) 0 [] d) :
    observe t (ap (raw I d) image) ≠ observe t question :=
  miss o u LimitChoices.Iteration.ok hd avoid imageClosed (imagePass _ u)

theorem allWide {d} (hd : Has 0 [] d (.arr M (T M)))
    {t : Ty} (o : t.ok 0) (u : 1 ≤ width t) (w : limit d ≤ width t) :
    observe t (ap (raw I d) image) ≠ observe t question :=
  fails o u hd (Probes.absent (i := next t) (by rw [wider]; omega) _ _)

theorem noDecoder {d} (hd : Has 0 [] d (.arr M (T M))) :
    ap (raw I d) image ≠ question := by
  let t := ArbitraryCarrier.label (limit d + 1)
  have w : width t = limit d + 1 := (Probes.shape _).2.2.2
  intro h
  exact allWide hd (ArbitraryCarrier.legalLabel _) (by rw [w]; omega) (by rw [w]; omega)
    (congrArg (observe t) h)

end F17.HLevels.Experiment
