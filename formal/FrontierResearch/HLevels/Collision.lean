import FrontierResearch.HLevels.Action

/-! Both colliding inputs and the common output pass full and fail
every test required of a split, with no missing-literal exception. -/
namespace F17.HLevels.Control
open F17.Stream Pure.Model Diagonal
open Tags (ap bot cb cp closedAp initial)
open LimitChoices.Iteration (M)
open Experiment (question restrict allowed pin next)
open CarrierAmplification (exceptAt invoke)
open Probes (width limit)
open FiniteSpecialisation.Relative (T)

variable {t : Ty} (o : t.ok 0) (u : 1 ≤ width t)

theorem badPin {i : Ty} (v : i.ok 0) (p : width i ≤ width t) (e : i = vv ∨ i = I) :
    ¬ holds (restrict 0 t) O initial (ap sent (code (pin 0 i))) := by
  intro h
  have k : ap (ap sent (code (pin 0 i))) (code i) = bot := h i v Tags.tiny (allowed p _)
  rw [atPin i e] at k
  exact (show bot .ground from k ▸ (show Fibre.hi .ground from Ent.refl))

include o u in
theorem cutFails : ¬ holds (restrict 0 t) (T O) initial cut := by
  intro p
  have k : (exceptAt (next t) sent bot).holds (Experiment.observe t cut) := by
    apply p t o _ (allowed (Nat.le_refl _) _) ExactStep.step ExactStep.closedStep
    intro i _ q s f cf hf v cv _ z cz _
    rw [ExactStep.run (show Closed (code i) from cp _) cf cv cz]
    intro eq
    obtain ⟨e,rfl,_,_⟩ := ExactStep.fields eq
    have same := PredicateChoices.inject e
    subst i
    rcases s rfl with rfl|rfl
    · have g := hf _ (show Closed (code (pin 0 vv)) from cp _) (Or.inr rfl)
      rw [weaken,weaken] at g
      exact badPin (t := t) validVV (Nat.zero_le _) (.inl rfl) g
    · have g := hf _ (show Closed (code (pin 0 I)) from cp _) (Or.inr rfl)
      rw [weaken,weaken] at g
      exact badPin (t := t) (show I.ok 0 by simp [I,Ty.ok]) u (.inr rfl) g
  rw [Experiment.observe,atCut t ExactStep.closedStep,invoke,ExactStep.run
    (show Closed (code (next t)) from cp _) sentClosed cb cb] at k
  exact k rfl

include u in
theorem transport {m A B} (h : Has 0 [] m (.arr A B)) (w : limit m ≤ 1)
    {v} (c : Closed v) (p : holds (restrict 0 t) A initial v) :
    holds (restrict 0 t) B initial (ap (raw I m) v) := by
  have a : ¬ contains (Experiment.literal t) 0 [] m :=
    Probes.absent (i := next t) (by rw [Experiment.wider]; omega) _ _
  exact typing (Experiment.permitted 0 t) h a (legalBase I)
    (fun _ => allowed (i := vv) (Nat.zero_le _) _) Stream.Raw.valid
    (by intro i q e; simp at e) v c p

include o u in
theorem encFails : ¬ holds (restrict 0 t) M initial encoded := by
  intro h
  have v := transport u (levels 1).1.decode small.1 (closedAp (closedRaw _ _) _) h
  change holds (restrict 0 t) (T O) initial (ap (raw I (load 1)) encoded) at v
  rw [readAt] at v
  exact cutFails o u v

def profile (A : Ty) (x : D) :=
  Closed x ∧ holds full A initial x ∧
  ∀ t : Ty, t.ok 0 → 1 ≤ width t → ¬ holds (restrict 0 t) A initial x

theorem common : profile M encoded :=
  ⟨closedAp (closedRaw _ _) _,normal encHas I _ Experiment.closed (Experiment.passes _ _),
    fun _ => encFails⟩

theorem preimage {x} (c : Closed x) (p : holds full body initial x)
    (e : ap (raw I enc) x = encoded) : profile body x := by
  refine ⟨c,p,?_⟩
  intro i v w h
  have k := transport w encHas small.2.2 c h
  rw [e] at k
  exact encFails v w k

theorem collision :
    profile body question ∧ profile body other ∧ other ≠ question ∧
    ap (raw I enc) other = ap (raw I enc) question ∧ profile M encoded :=
  ⟨preimage Experiment.closed (Experiment.passes _ _) rfl,
    preimage (closedAp (closedRaw _ _) _) (normal decHas I _ common.1 common.2.1) equal,
    distinct,equal,common⟩

end F17.HLevels.Control
