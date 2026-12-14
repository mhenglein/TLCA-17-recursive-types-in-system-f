import FrontierResearch.EarlierChoice.Second

/-! The same F split supplies both observations. The observation visible only at the predecessor must fail the countable test. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open NestedChoices (F sample)
variable {s : Ty} {e d : Tm}

structure Challenge (s : Ty) (e d : Tm) : Prop where
  two : ∃ z t : Node,
    trace forest e d sample z ∧ StarSignal s z ∧ (∀ p, sees p s z ↔ separate p) ∧
    trace forest e d (take z) t ∧ Hidden s t
  large : ¬Simple s

theorem challenge (u : Embeds 0 (F s) s e d) : Challenge s e d := by
  obtain ⟨z,f⟩ := ExactResources.existsTrace forest u sample
  obtain ⟨t,g⟩ := ExactResources.existsTrace forest u (take z)
  have l : StarSignal s z := fun p =>
    (ChoiceUnions.through u f (policy p) none).symm.trans (startOld p s)
  have a (p) : sees p s z ↔ separate p :=
    (traceTest u.code u.decode f p).symm.trans (startNow p s)
  have b : Hidden (F s) (take z) := by
    constructor
    · intro p
      rw [← isOld,expandF]
      exact laterF _ _ _
    intro p
    change (see p (F s) emptyV).now _ ↔ _
    rw [expandF,earlyF]
    exact a p
  have v := through b u.code u.decode g
  exact ⟨⟨z,t,f,l,a,g,v⟩,fun h => incompatible h v⟩

theorem required (o : s.ok 0) (c : Has 0 [] e (.arr (F s) s))
    (h : Has 0 [] d (Interaction.recursion s (F a))) (w : Algebra.Law s e d) :
    Challenge s e (NestedChoices.decode s d) :=
  challenge (NestedChoices.split o c h w)

theorem noF (h : Simple s) : ¬Embeds 0 (F s) s e d :=
  fun u => (challenge u).large h

theorem noFullF (h : Simple s) (o : s.ok 0) (c : Has 0 [] e (.arr (F s) s))
    (g : Has 0 [] d (Interaction.recursion s (F a))) : ¬Algebra.Law s e d :=
  fun w => (required o c g w).large h

end F17.EarlierChoice
