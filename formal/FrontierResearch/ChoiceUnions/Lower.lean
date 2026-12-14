import FrontierResearch.ChoiceUnions.Observe

/-! An actual term demand on each of the two maps compares
the two bit strings by means of a single chosen leaf. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {p q : Pair}

noncomputable def maps := use (use d d) (use (use d d) (omitArg y))
noncomputable def question := need 3 maps
noncomputable def input := need 2 (use question y)
noncomputable def fold := use input y
noncomputable def child := need 1 (use fold y)

theorem oneBit (p s t i) :
    arr forest (arr forest (key i) (leftChoice s))
      (arr forest (arr forest (key i) (rightChoice t))
        (arr forest (payload (policy p) (key i)) (rightChoice t))) none maps ↔
    (bit s i → bit t i) := by
  unfold maps leftChoice rightChoice
  rw [rootAt _ _ _ _ (atTipOf _ _ (omittedAt _ _ (markedY _))),
    rootAt _ _ _ _ (omittedAt _ _ (markedY _)),skippedAt _ _ _ (markedOK _),
    access,access]
  exact ⟨fun h a => Classical.byContradiction (fun e => h a e),
    fun h a e => False.elim (e (h a))⟩

theorem equal (p s t) :
    handler (policy p) (leftChoice s) (rightChoice t) none question ↔ s = t := by
  rw [handler,question,look,← forceBit]
  constructor
  · exact fun h i => (oneBit p s t i).mp (h _ (keyOK i) ⟨i,rfl⟩)
  rintro h X _ ⟨i,rfl⟩
  exact (oneBit p s t i).mpr (h i)

theorem differs (p s) :
    layer (policy p) (leftChoice s) none input ↔ ¬ p.2 s := by
  rw [layer,input,look]
  constructor
  · intro h g
    have u := h (rightChoice s) (markedOK _) (.inr ⟨s,g,rfl⟩)
    exact (rootFalse _ _ _).mp u ((equal p s s).mpr rfl)
  rintro h X m (a|⟨t,e,rfl⟩)
  · rw [useAt];exact fun _ v _ => m v _ a
  apply (rootFalse _ _ _).mpr
  intro u
  exact h ((equal p s t).mp u ▸ e)

theorem folded (p s) :
    arr forest (arr forest (layer (policy p) (leftChoice s)) (leftChoice s))
      (leftChoice s) none (use fold y) ↔ ¬ p.2 s := by
  unfold fold leftChoice
  rw [rootFalse _ _ (bit s),rootFalse _ _ (bit s)]
  exact (Classical.not_not).trans (differs p s)

theorem lower (p : Pair) : test (policy p) Jty none child ↔ separate p := by
  rw [unfoldJ,child,look]
  constructor
  · exact fun h s a => (folded p s).mp
      (h _ (markedOK _) (.inr ⟨s,a,rfl⟩))
  rintro h X m (a|⟨s,o,rfl⟩)
  · rw [useAt];exact fun _ v _ => m v _ a
  exact (folded p s).mpr (h s o)

end F17.ChoiceUnions
