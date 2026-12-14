import FrontierResearch.PackageDepth.Equation

/-! The full open law for D forces unbounded depth on a single carrier, including carriers outside the package family. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
variable {A : Frame} {s t : Ty} {z : Node} {e d : Tm}
open Bottom (floor initial)

open Body (D decode)
variable {c r f g : Tm} {k : Nat}

theorem full (o : s.ok 0) (u : Has 0 [] c (.arr (D s) s))
    (v : Has 0 [] r (Interaction.recursion s (D a))) (h : Algebra.Law s c r) :
    Embeds 0 (F (box s)) s c (decode s r) ∧ Unbounded s :=
  ⟨Body.split o u v h,necessary (Body.split o u v h)⟩

theorem anyUpper (u : Unbounded s) (v : Embeds 0 s t e d) (n) :
    ∃ q, Leap (tower floor n) t q := by
  obtain ⟨_,_,a⟩ := u n
  exact transmit v a

theorem noLaw (u : Embeds 0 s (boxes t k) e d) (w : Embeds 0 t M f g)
    (a₁ : Has 0 [] c (.arr (D s) s)) (a₂ : Has 0 [] r (Interaction.recursion s (D a))) :
    ¬ Algebra.Law s c r :=
  fun h => avoids (full u.source a₁ a₂ h).2 w k u

theorem combined (v : Embeds 0 Jty s e d) (w : Embeds 0 s M f g) (n) :
    let b := boxes s (n+1)
    LimitedOffers.Excluded b ∧ LimitedOffers.NoLaw b ∧
    (∀ c r, ¬ Embeds 0 (F (box b)) b c r) ∧
    (∀ c r, Has 0 [] c (.arr (D b) b) → Has 0 [] r (Interaction.recursion b (D a)) →
      ¬ Algebra.Law b c r) := by
  have a := self (fitsBox v.target (n+1))
  exact ⟨(interval v w n).1,(interval v w n).2,noSplit a w,fun _ _ => noLaw a w⟩

end F17.PackageDepth
