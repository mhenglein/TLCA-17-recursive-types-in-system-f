import FrontierResearch.BranchOffers.Cert

/-! Put a countable record at every disjoint pair. Two complementary partitions have matching records, giving a union with overlap. -/
namespace F17.BranchOffers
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
  reaches here below last chain ready later variance fromHere same included arr Policy test interp allT y d need use omitArg useAt key keyOK atLabel)
variable {p q : Pair} {R : Type} [Cost R]

open ExactResources (Counts counted naturals)
open ChoiceUnions (worlds nodes)

abbrev Address := Bool × Nat × World × Node

theorem countAddr : Counts Address :=
  counted ⟨Bool.toNat,by intro i j;cases i <;> cases j <;> simp⟩
    (counted naturals (counted worlds nodes))

def code (p : Pair) (s : ListV) (i : Address) :=
  let x := s i.2.1
  (if i.1 then x else ChoiceUnions.layer (star p) x) i.2.2.1 i.2.2.2

theorem reads {s t} (e : code p s = code q t) : agrees p q s := by
  intro n
  have v : s n = t n := funext fun i => funext (fun z => congrFun e (true,n,i,z))
  have w : ChoiceUnions.layer (star p) (s n) = ChoiceUnions.layer (star q) (t n) :=
    funext fun i => funext (fun z => congrFun e (false,n,i,z))
  rwa [← v] at w

theorem collide {U : Pair → Pair → Prop} (h : ∀ p, Cert p (U p)) :
    ∃ p b, separate p ∧ ¬separate b ∧ U p b := by
  classical
  let s (p) := Classical.choose (h p)
  apply Classical.byContradiction
  intro n
  apply ChoiceUnions.noRecord countAddr (fun p => code p (s p))
  intro p q hp _ e
  apply Classical.byContradiction
  intro v
  exact n ⟨p,_,hp,v,Classical.choose_spec (h p) q (reads e)⟩

end F17.BranchOffers
