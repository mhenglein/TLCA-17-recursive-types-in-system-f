import FrontierResearch.HLevels.Family
import FrontierResearch.HLevels.Collision

/-! At one actual iterator type, a mixed tree can fail membership and
a passing value can lie outside the trees. The latter defeats every
typed decoder on the same input, even though wrap is injective. -/
namespace F17.HLevels
open Pure.Model Diagonal
open Tags (ap initial closedAp)
open LimitChoices.Iteration (M wrap typed iter)
open FiniteSpecialisation.Relative (T)
open Experiment (image question)

theorem acceptedImage : holds full M initial image :=
  normal typed I _ Experiment.closed (Experiment.passes _ _)

theorem changedImage : ¬ HLevels.fixed image := by
  intro h
  rw [HLevels.fixed,Experiment.image,rawRebuild Experiment.closed] at h
  apply Experiment.noDecoder outHas
  rw [Experiment.image,rawOut Experiment.closed]
  exact injective (closedAp (closedRaw _ _) _) Experiment.closed h

theorem outsideTree : ¬ Mixed.Tree image := fun h => changedImage (Mixed.validTree h).2

theorem independent :
    (Mixed.Tree Mixed.loop ∧ ¬ holds full M initial Mixed.loop) ∧
    (holds full M initial image ∧ ¬ Mixed.Tree image) :=
  ⟨⟨Mixed.loopTree,Mixed.rejected⟩,acceptedImage,outsideTree⟩

/-- The separation holds with genuine iteration and one graph in
the unrestricted semantics, regardless of the typed decoder. -/
theorem contrast :
    Has 0 [] wrap (.arr body M) ∧ Has 0 [] out (.arr M body) ∧
    ArbitraryCarrier.iterLaw M wrap iter ∧
    (∀ n, Embeds 0 (layer n) M (store n) (load n) ∧ stableAt (store n)) ∧
    (∀ n e d, ¬ Embeds 0 M (layer n) e d) ∧
    (∀ e d, ¬ Embeds 0 body M e d) ∧
    (∃ u, ∀ x, Closed x → ap (raw I u) (ap (raw I wrap) x) = x) ∧
    ∃ x, Closed x ∧ holds full body initial x ∧
      ∀ d, Has 0 [] d (.arr M body) → ap (raw I d) (ap (raw I wrap) x) ≠ x :=
  ⟨typed,outHas,LimitChoices.Iteration.law,levels,fun n _ _ => strict n,
    fun _ _ => Layered.IteratorH.noSplit,⟨unchecked,fun _ h => allInputs h⟩,
    ⟨question,Experiment.closed,Experiment.passes _ _,fun _ p => Experiment.noDecoder p⟩⟩

/-- The literal requirement is local to the term being run. Other
variables may stand for arbitrary closed graphs if they still pass
their assigned types in the single test in question. -/
theorem context {t N : Ty} (o : t.ok 0) (u : 1 ≤ Probes.width t) (on : N.ok 0)
    {k Γ m} (p : Has k Γ m (T N)) (avoid : ¬ contains (Experiment.literal t) k Γ m)
    {ρ} (r : Valid ρ) (h : matchesEnv (Experiment.restrict (Experiment.leading N) t)
        initial Γ ρ) :
    Experiment.observe t (val m (coded (base I)) ρ) ≠ Experiment.observe t question :=
  Experiment.distinguish o u on
    (typing (Experiment.permitted _ _) p avoid (legalBase I)
      (fun _ => Experiment.allowed (i := vv) (Nat.zero_le _) _) r h)

theorem noTerm {N : Ty} (on : N.ok 0) {m} (p : Has 0 [] m (T N)) :
    raw I m ≠ question := by
  let t := ArbitraryCarrier.label (Probes.limit m + 1)
  have w : Probes.width t = Probes.limit m + 1 := (Probes.shape _).2.2.2
  have a : ¬ contains (Experiment.literal t) 0 [] m :=
    Probes.absent (i := Experiment.next t) (by rw [Experiment.wider,w]; omega) _ _
  intro h
  exact context (t := t) (ArbitraryCarrier.legalLabel _) (by rw [w]; omega) on p a
    Stream.Raw.valid (by intro i q g; simp at g) (congrArg (Experiment.observe t) h)

/-- Compare two genuine maps out of H(M) at the same input. Every
required failure holds for the second map, including at the very
policies in which the original map's output passes. -/
theorem comparison :
    Has 0 [] Control.enc (.arr body M) ∧ Has 0 [] Control.dec (.arr M body) ∧
    Control.profile body question ∧ Control.profile body Control.other ∧
    Control.other ≠ question ∧ ap (raw I Control.enc) Control.other =
      ap (raw I Control.enc) question ∧ Control.profile M Control.encoded ∧
    ∀ t : Ty, t.ok 0 → 1 ≤ Probes.width t →
      holds (Experiment.restrict 0 t) M initial image ∧
      ¬ holds (Experiment.restrict 0 t) M initial Control.encoded := by
  obtain ⟨a,b,c,d,e⟩ := Control.collision
  exact ⟨Control.encHas,Control.decHas,a,b,c,d,e,
    fun t o u => ⟨Experiment.imagePass t u,e.2.2 t o u⟩⟩

end F17.HLevels
