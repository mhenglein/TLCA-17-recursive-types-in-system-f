import FrontierResearch.ChoiceUnions.Lower

/-! A fresh layer prevents the earlier choice from using
the Church root. No limitation on the other demands. -/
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

noncomputable def wrapper (z) := need 3 (use (omitArg z) (omitArg (omitArg y)))
noncomputable def source (z) := need 0 (use (wrapper z) y)

theorem wraps (p : Pair) (U : Mark) (o : persistent U) (z) :
    handler (policy p) U base none (wrapper z) ↔ ¬ U none z := by
  rw [handler,wrapper,look]
  have v (X : Mark) :
      arr forest (arr forest X U) (arr forest (arr forest X base)
        (arr forest (payload (policy p) X) base)) none
          (use (omitArg z) (omitArg (omitArg y))) ↔ ¬ U none z := by
    unfold base
    rw [rootAt _ _ _ _ (omittedAt _ _ (omittedAt _ _ (markedY _))),skippedAt _ _ _ o,
      skippedAt _ _ _ (show persistent (arr forest (payload (policy p) X) (marked fun _ => True))
        from fun e w f j r => f j (chain e r)),skippedAt _ _ _ (markedOK _)]
    rfl
  exact ⟨fun h => (v _).mp (h _ (keyOK (0,true)) ⟨_,rfl⟩),fun h X _ _ => (v X).mpr h⟩

theorem oneMore (p : Pair) (t z) :
    test (policy p) (T t) none (source z) ↔ test (policy p) t none z := by
  rw [test,unfoldT,layer,source,look]
  have v : arr forest (handler (policy p) (test (policy p) t) base) base none
      (use (wrapper z) y) ↔ test (policy p) t none z :=
    (rootFalse _ _ _).trans ((not_congr (wraps p _ (later (policy p) t (initOK forest)) z)).trans
      Classical.not_not)
  constructor
  · exact fun h => v.mp (h base (markedOK _) rfl)
  intro h X _ a
  change X = base at a
  subst X
  exact v.mpr h

theorem onlyZero {e d t z} (h : trace forest e d (source z) t) : zeroOnly t := by
  have k : PairedTraces.validAt 0 (source z) :=
    PairedTraces.node 0 (u := 3) (by decide) y z 0
  exact (PairedTraces.chosen 0 (PairedTraces.validTrace 0 k h)).1

theorem church (e d : Tm) : ¬ Embeds 0 (T Jty) Jty e d := by
  intro a
  obtain ⟨q,h⟩ := ExactResources.existsTrace forest a (source child)
  exact impossible q (onlyZero h)
    (fun p => (through a h (policy p) none).symm.trans ((oneMore p Jty child).trans (lower p)))

theorem noFull {e r} (c : Has 0 [] e (.arr (T Jty) Jty))
    (h : Has 0 [] r (Interaction.recursion Jty (T a))) :
    ¬ Algebra.Law Jty e r :=
  fun l => church _ _ (CarrierAmplification.Full.split BinderPrices.jOK c h l)

end F17.ChoiceUnions
