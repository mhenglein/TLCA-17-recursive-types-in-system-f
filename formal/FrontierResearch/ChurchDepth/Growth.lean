import FrontierResearch.ChurchDepth.Sequence

/-! The same carrier is reused at distinct outputs. The number of handler requests grows at each fork. -/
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

open ExactResources (weight weightZero weightOne weightSum)

noncomputable def size (q : Node) : Int :=
  weight (fun _ => 1) (forest.tm.arg (forest.ty.result q))

theorem startSize : size (output 0) = 1 := by
  simp only [size,output,line,Entry.out,store,endAt,Slot.left,Slot.right,
    weightSum,weightOne,weightZero,Int.add_zero]

theorem growth (n) : size (output (n+1)) = 1 + size (output n) + size (output n) := by
  rw [output,line]
  simp only [size,advance,Entry.out,store,endAt,Slot.left,Slot.right,
    weightSum,weightOne,output,Int.add_assoc]

theorem positive (n) : 0 < size (output n) := by
  induction n with
  | zero => rw [startSize]; decide
  | succ n h => rw [growth]; omega

theorem increasing {m n : Nat} (h : m < n) : size (output m) < size (output n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have p := positive n
    rw [growth]
    by_cases k : m = n
    · subst m; omega
    have := ih (by omega)
    omega

theorem injective : Function.Injective output := by
  intro m n h
  rcases Nat.lt_trichotomy m n with u|u|u
  · have v := increasing u
    rw [h] at v
    omega
  · exact u
  have v := increasing u
  rw [h] at v
  omega

end F17.ChurchDepth
