import FrontierResearch.ChurchDepth.Reduce
import FrontierResearch.ChurchDepth.Post
import FrontierResearch.ChurchDepth.Growth

/-! One fixed typed pair meets the entire depth test. The constructor nevertheless admits no term-closed decoder. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open PackageDepth (Leap Unbounded tower boxes)
open PackageDepth.Bottom (floor)
open LimitChoices.Iteration (M)
open EarlierChoice (box)
open NestedChoices (F)

theorem allEntries (W : Web) : Shape W enc := by
  apply shapeOf
  let ξ := shift W.D (empty W.L (Bag W.D))
  let ρ := shift W.L (push (empty W.D (Bag W.D)))
  exact actionUpper (P := project W) church (.var 0) (shift W.D (push ξ)) (push ρ)
    (u := bill W (Bag W.D × Bag W.D)) (extraction W ξ ρ)

theorem allHeights (n : Nat) :
    EmptyPath.emptyPath (output (n+1)) ∧ Leap (tower floor n) church (output (n+1)) :=
  every ok maps traces n

theorem passesAll : Unbounded church := unbounded ok maps traces

theorem outside {t f g} (v : Embeds 0 t M f g) (k e d) :
    ¬ Embeds 0 church (boxes t k) e d := PackageDepth.avoids passesAll v k

theorem everyDecoder {d : Tm} {Q : Nat → Node}
    (v : Chain (trace forest enc d) Q) (n) :
    ¬ Strict enc d (source (level n) (Q n)) (Q (n+1)) :=
  noChoice (allEntries forest) v n

theorem noDecoder {d : Tm} (h : d.bound 0) : ¬ LeftInv d enc :=
  noDecoderOf (allEntries forest) h

theorem noLaw {r : Tm} (v : Has 0 [] r (Interaction.recursion church (D a))) :
    ¬ Algebra.Law church enc r := noLawOf (allEntries forest) v

theorem result :
    church.ok 0 ∧ Maps (F (box church)) church enc dec ∧
    Function.Injective output ∧ Chain (Link enc dec) output ∧
    (∀ n, EmptyPath.emptyPath (output (n+1)) ∧ Leap (tower floor n) church (output (n+1))) ∧
    loses forest enc ∧ (∀ d : Tm, d.bound 0 → ¬ LeftInv d enc) :=
  ⟨ok,maps,injective,links,allHeights,lost (allEntries forest),fun _ h => noDecoder h⟩

end F17.ChurchDepth
