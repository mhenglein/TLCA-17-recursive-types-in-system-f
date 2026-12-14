import FrontierResearch.FamilyPrices.Boundary

/-! In a two-child observation the constructor also accepts a redistribution of the inherited requests. This collides at an actual tree entry. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FiniteSpecialisation.Relative (T)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
namespace Fold

def fork (W : Web) (z x y) :=
  require W 0 (ask W (require W 0
    (W.tm.code (single (skip W x) + single (skip W y)) (skip W (skip W z)))) z)

theorem two {P : Event W} {a b x y j k} (u : P a b j) (v : P x y k) :
    Many W P (single a + single x) (single b + single y) (j+k) := by
  simpa only [addZero] using Many.cons u (Many.cons v Many.nil)

theorem branch {P : Pred W.D} {a b c l x y} (z : W.D)
    (u : child W P a x c) (v : child W P b y l) :
    H W (child W P) (fork W z a b) (fork W z x y) (c+l) := by
  have h := B.move 0 (D.move (skip W (skip W z)) (two (C.move 0 u) (C.move 0 v)))
  have r := B.move 0 (D.move z (Many.cons h Many.nil))
  simpa only [addZero,H,fork,require,ask,skip] using r

def tagOf (W : Web) (z) := TraceRelabeling.start W 0 z
def request (W : Web) (z) := single (ask W (tagOf W z) (tagOf W z))

theorem leafHit (W : Web) (z) :
    Tree W (endAt W (request W z) (tagOf W z)) := by
  have v : H W (child W (Tree W)) (tagOf W z) (tagOf W z) 0 := .move 0 (.move z .nil)
  simpa only [pack,addZero,request] using builds v

theorem forced {x y z b : W.D} (h : fork W z x x = fork W z y b) : x = y := by
  let get (q : W.D) := W.tm.arg (W.ty.result q)
  have e := congrArg get h
  simp only [get,fork,require,ask,Slot.left,Slot.right] at e
  have k := congrArg get (ExactResources.singleEq e)
  simp only [get,Slot.left,Slot.right] at k
  have u : fits (fun t => t = skip W x) (single (skip W x) + single (skip W x)) := by
    change fits _ (ExactResources.bag [skip W x,skip W x])
    simp [ExactResources.fitsAt]
  rw [k] at u
  have j : skip W y = skip W x := (fitsMembers _ _).mp u _ ⟨[skip W y,skip W b],rfl,
    List.mem_cons_self⟩
  simpa only [skip,Slot.right] using congrArg W.tm.result j.symm

theorem nonempty {a : W.D} (v : Tree W a) : W.tm.arg (W.ty.result a) ≠ 0 := by
  apply v
  rintro _ ⟨p,z,k,_,rfl⟩ e
  simp only [pack,endAt,Slot.left,Slot.right] at e
  exact ExactResources.singleNe _ (ExactResources.sumZero e).1

theorem shifted (z y b : W.D) (e : W.tm.arg (W.ty.result y) = 0) :
    ¬allAt W (Tree W) (fork W z y b) := by
  intro h
  simp only [allAt,fork,require,ask,Slot.left,Slot.right,atOne,forall_eq] at h
  have j := h (skip W y) ⟨[skip W y,skip W b],rfl,List.mem_cons_self⟩
  rw [skip,Slot.right] at j
  exact nonempty j e

theorem collision (W : Web) (z : W.D) :
    ∃ p q v, W.tm.result (W.ty.result p) = z ∧ p ≠ v ∧ allAt W (Tree W) p ∧ ¬allAt W (Tree W) v ∧ Tree W q ∧
      trace W enc dec p q ∧ table W enc q (single v) := by
  let s := tagOf W z
  let l := request W z
  let x := endAt W l s
  let y := endAt W 0 s
  let b := endAt W (l+l) s
  let p := fork W z x x
  have a : child W (Tree W) x s l := ⟨rfl,leafHit _ _⟩
  have v := branch z a a
  refine ⟨p,_,fork W z y b,by simp [p,fork,require,ask,Slot.right],?_,?_,
    shifted z y b (by simp [y,endAt,Slot.left,Slot.right]),
    builds v,allTrees v,?_⟩
  · intro e
    have r := congrArg (fun a => W.tm.arg (W.ty.result a)) (forced (W := W) e)
    simp only [x,y,endAt,Slot.left,Slot.right] at r
    exact ExactResources.singleNe _ r
  · intro h j i g
    simp only [p,fork,require,ask,Slot.left,Slot.right,atOne] at j
    subst h
    simp only [Slot.left,Slot.right] at g
    have u : fits (fun t => t = skip W x) (single (skip W x) + single (skip W x)) := by
      change fits _ (ExactResources.bag [skip W x,skip W x])
      simp [ExactResources.fitsAt]
    have o : i = skip W x := (fitsMembers _ _).mp u _ g
    rw [o,skip,W.tm.right]
    exact a.2
  have u : child W (fun _ => True) y s 0 := ⟨rfl,trivial⟩
  have e : child W (fun _ => True) b s (l+l) := ⟨rfl,trivial⟩
  have o := branch z u e
  rw [zeroAdd] at o
  have changed := putAt o p (Bag W.D) (empty _ _) (empty _ _)
  -- The result address need not coincide with the input in the table.
  exact changed

end Fold

end F17.FamilyPrices
