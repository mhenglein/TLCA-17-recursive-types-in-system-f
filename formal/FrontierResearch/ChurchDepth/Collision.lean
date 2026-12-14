import FrontierResearch.ChurchDepth.Sequence

/-! Every tested fork has a second input for the same output. Only the distribution of inherited requests changes. -/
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

open PackageDepth (arm fork)
open ChoiceUnions (need use)
open ExactResources (singleEq)

theorem recoverN {x z} (h : EmptyPath.N x = EmptyPath.N z) : x = z := by
  have a := congrArg (fun p => forest.tm.arg (forest.ty.result p)) h
  simp only [EmptyPath.N,require,use,ask,Slot.left,Slot.right] at a
  have b := congrArg forest.tm.result (singleEq a)
  simp only [Slot.right] at b
  exact singleEq (by simpa only [Slot.left] using congrArg forest.tm.arg b)

theorem recoverArm {t i j x z} (h : arm t i x = arm t j z) : x = z := by
  have a := congrArg (fun p => forest.tm.arg (forest.ty.result p)) h
  simp only [arm,need,require,use,ask,Slot.left,Slot.right] at a
  simpa only [Slot.right] using congrArg forest.tm.result (singleEq a)

theorem recoverPair {t x z u} (h : pair t x x = pair t z u) : x = z := by
  have a := congrArg (fun p => forest.tm.arg (forest.ty.result p)) h
  simp only [pair,need,require,Slot.left,Slot.right] at a
  have v : fits (fun p => p = arm t 0 x ∨ p = arm t 1 x)
      (single (arm t 0 x) + single (arm t 1 x)) := by
    change fits _ (ExactResources.bag [arm t 0 x,arm t 1 x])
    simp [ExactResources.fitsAt]
  rw [a] at v
  have k := (fitsMembers _ _).mp v (arm t 0 z)
    ⟨[arm t 0 z,arm t 1 u],rfl,List.mem_cons_self⟩
  exact k.elim (fun g => recoverArm g.symm) (fun g => recoverArm g.symm)

noncomputable def shifted (t : Nat) (b : Entry) :=
  EmptyPath.N (pair t (endAt forest 0 b.body)
    (endAt forest (b.requests + b.requests) b.body))

theorem changed (t : Nat) (b : Entry) (u : b.requests ≠ 0) :
    source t b.out ≠ shifted t b := by
  intro h
  have k := congrArg (fun p => forest.tm.arg (forest.ty.result p))
    (recoverPair (recoverN h))
  exact u (by simpa only [Entry.out,endAt,Slot.left,Slot.right] using k)

theorem otherAt (t : Nat) (b : Entry) (out : Node) :
    table forest enc (pack forest out (source t b.body) (b.requests + b.requests))
      (single (shifted t b)) := by
  have u : child forest (fun _ => True) (endAt forest 0 b.body) b.body 0 :=
    ⟨rfl,trivial⟩
  have v : child forest (fun _ => True)
      (endAt forest (b.requests + b.requests) b.body) b.body (b.requests + b.requests) :=
    ⟨rfl,trivial⟩
  have a := wrap (forkAt t u v)
  rw [zeroAdd] at a
  exact putAt a out (Bag Node) (empty _ _) (empty _ _)

theorem collision (n) : ∃ p, source (level n) (output n) ≠ p ∧
    table forest enc (output (n+1)) (single p) :=
  ⟨_,changed (level n) (line n) (occupied n),otherAt _ _ (source (level n) (output n))⟩

theorem notStrict (n) : ¬ Strict enc dec (source (level n) (output n)) (output (n+1)) := by
  intro h
  obtain ⟨_,a,v⟩ := collision n
  exact a (singleEq (h.2 _ v)).symm

theorem failure : ¬LeftInv dec enc := by
  intro h
  have l : Embeds 0 (D church) church enc dec :=
    ⟨PackageDepth.Body.okD ok,ok,typed.1,typed.2,h⟩
  exact notStrict 0 ⟨traces.2 0,fun k => (ExactResources.costOnly l (traces.2 0) k).mp⟩

end F17.ChurchDepth
