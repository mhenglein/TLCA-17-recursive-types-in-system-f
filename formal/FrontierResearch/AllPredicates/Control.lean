import FrontierResearch.AllPredicates.Single

namespace F17.Layered.Rows
open Pure.Model
open Tags (Can ap bot cb cp codes)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Request (ctor)
open ReplyFinite.Pointwise (env good equal)

theorem pointwise :
    Has 4 ΓD ReplyRange.reply (H a) ∧
    Good ReplyRange.assignment ΓD ReplyRange.tags env ∧ env 4 = bot ∧ env 10 = bot ∧
    Tags.val ReplyRange.reply ReplyRange.tags env = ReplyFinite.handler ∧
    ¬ Refine.TotalMap (add (name a) (add (name a) (add (name a) seed))) env := by
  refine ⟨ReplyRange.replyTyped,good,rfl,rfl,equal,fun p => ?_⟩
  exact Refine.misses (t := a) ReplyRange.replyTyped good p rfl rfl equal

theorem controls :
    Has 0 [] (ctor ReplyRange.reply) (.arr (P N) N) ∧
    Has 0 [P N] ReplyRange.read (P N) ∧
    Has 1 [P N,FiniteSpecialisation.Joint.K a] ReplyRange.fold a ∧
    Conv ReplyRange.read (.var 0) ∧ Conv ReplyRange.fold rhs ∧
    Has 0 [] Probes.control (RType N) ∧
    ¬ Algebra.Law N (ctor ReplyRange.reply) Probes.control :=
  ⟨ReplyRange.typed,ReplyRange.equations.1,ReplyRange.equations.2.1,
    ReplyRange.equations.2.2.1,ReplyRange.equations.2.2.2,
    Probes.inhabited,exclusion ReplyRange.replyTyped Probes.inhabited⟩

/-- The extra typing of a is consistent with the other slots.
It is copying the specific sample that fails. -/
theorem inhabited :
    Good ReplyRange.assignment ΓD ReplyRange.tags Stream.Raw.empty ∧
    Refine.TotalMap (add (name a) (add (name a) (add (name a) seed))) Stream.Raw.empty ∧
    Extra id a Stream.Raw.empty := by
  refine ⟨⟨good.g,ce,good.l,fun _ _ _ => Tags.basic _ _ _ _⟩,?_,?_⟩
  · intro x _
    change (name a).holds (ap bot x)
    rw [Tags.apBot]
    exact (name a).base
  intro X
  refine ⟨?_,?_,Tags.basic _ _ _ _⟩
  · intro x _ _
    change (name a).holds (ap bot x)
    rw [Tags.apBot]
    exact (name a).base
  intro x _ _
  change X.holds (ap bot x)
  rw [Tags.apBot]
  exact X.base

end F17.Layered.Rows
