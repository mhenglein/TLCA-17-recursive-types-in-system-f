import FrontierResearch.ChoiceUnions.Church

/-! Every observation must be reproducible with only the
fixed label along the result path, through the same injection.
Both recovery examples pass the general interpretation test. -/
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


def keeps (w : Web) (s t : Ty) (e d : Tm) :=
  ∃ f : w.D → w.D, Function.Injective f ∧ (∀ p, trace w e d p (f p)) ∧
    ∀ p (m : Policy w) i, test m s i p ↔ test m t i (f p)

theorem every (w : Web) {s t e d} (a : Embeds 0 s t e d) : keeps w s t e d := by
  obtain ⟨f,k,v⟩ := ExactResources.embedding w a
  exact ⟨f,k,fun p => (v p).1,fun p => through a (v p).1⟩

def copies (t : Ty) (e d : Tm) :=
  ∃ f : Node → Node, Function.Injective f ∧ (∀ p, trace forest e d p (f p)) ∧
    ∀ z, (∀ u, PairedTraces.Down (f (source z)) u → zeroOnly u) ∧
      ∀ p, test (policy p) t none (f (source z)) ↔ test (policy p) t none z

theorem general {t e d} (a : Embeds 0 (T t) t e d) : copies t e d := by
  obtain ⟨f,k,v,u⟩ := every forest a
  refine ⟨f,k,v,fun z => ⟨?_,fun p => (u _ _ _).symm.trans (oneMore p t z)⟩⟩
  have h : PairedTraces.validAt 0 (source z) :=
    PairedTraces.node 0 (u := 3) (by decide) y z 0
  have s := PairedTraces.validTrace 0 h (v (source z))
  exact fun _ b => (PairedTraces.chosen 0 (PairedTraces.descend 0 s b)).1

theorem full {t e r} (o : Ty.ok 0 t) (c : Has 0 [] e (.arr (T t) t))
    (h : Has 0 [] r (Interaction.recursion t (T a))) (law : Algebra.Law t e r) :
    copies t e (CarrierAmplification.Full.decode t r) :=
  general (CarrierAmplification.Full.split o c h law)

open FiniteSpecialisation in
theorem packages (w : Web) :
    keeps w (Joint.P Joint.N) Joint.N Joint.make Joint.decode ∧
    keeps w (Binary.F Binary.N) Binary.N Binary.make Binary.decode :=
  ⟨every w ErasedArguments.joint,every w Binary.reader⟩

end F17.ChoiceUnions
