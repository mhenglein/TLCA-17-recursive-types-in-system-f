import FrontierResearch.FamilyPrices.Swap
import FrontierResearch.FamilyPrices.Bound

/-! Plain typed comparisons of every arity pass. One paid comparison excludes every common typed encoder, without a decoder hypothesis. -/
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

open TraceRelabeling (require ask skip Link forest leaf)
open FamilyTraces (Kt pair po io)
namespace Swap

theorem plain (m : FamilyTraces.Menu w) σ (z : Terms w) (b : ι → Bool) (i) :
    FamilyTraces.test m (pair I) σ (fun j => row (w j) (z j) (b j) i) := by
  intro _ _ _ _ _ _
  simp only [row,line,G,require,ask,Slot.right,FamilyTraces.test,Slot.left,atSingles,head]
  exact id

theorem raw [Nonempty ι] (m : FamilyTraces.Reading w)
    (z : Terms w) (b : ι → Bool) (i) :
    m.term (fun j => row (w j) (z j) (b j) i) := by
  simp only [row,line,G,require,ask,m.arrow,m.poly,atSingles]
  intros
  assumption

theorem goodPrice (c : Tariff V W) (σ a b r) :
    read c I σ (G W b) (G V a) r ↔ r = 0 := by
  rw [I,readAll]
  simp only [G,require,Slot.left,Slot.right,one]
  constructor
  · intro h
    have z := h.2 trivial trivial (fun _ _ i => i = 0) 0 rfl
    exact (Int.add_zero r).symm.trans z
  rintro rfl
  constructor
  · intro x h
    rwa [Int.zero_add]
  intro _ _ P x h
  rwa [Int.zero_add]

theorem samePrice (c : Tariff V W) (σ a b r) :
    read c (pair I) σ (line W b true) (line V a true) r ↔ r = 0 := by
  simp only [FamilyTraces.pair,Kt,line,B,Bool.not_true,Bool.false_eq_true,if_false,if_true,one,
    endLeft,show ∀ b, W.tm.result (skip W b) = b from fun b => W.tm.right _ b,goodPrice,forall_eq,Int.add_zero]

theorem crossPrice (c : Tariff V W) (σ a b r) :
    read c (pair I) σ (line W b false) (line V a true) r := by
  rw [FamilyTraces.pair,line,line,one]
  intro x u
  simp only [Swap.B,Bool.false_eq_true,if_true,if_false,Kt,readArr,skip,ask,Slot.left,Slot.right,
    oneSupply,allIn,goodPrice] at u
  have no (v : W.D) (h : member v 0) : False :=
    (fitsMembers _ _).mp (fitsEmpty (nothing _)) _ h
  have f (i : Int) : x + i = 0 := u i (fun _ h => False.elim (no _ h))
  have j := f 0
  have g := f 1
  omega

theorem conflict {e : Tm} (h : Has 0 [] e (.arr (pair I) (pair I))) (a : V.D) (b : W.D)
    (p : table V e (row V a true true) (single (row V a true false)))
    (q : table W e (row W b false true) (single (row W b false false))) : False := by
  let m := fixed (zero V W)
  have u := entry h m (init V W) p (b := fun _ : Unit => row W b false true)
    (k := fun _ => single (row W b false false)) (fun _ => q) (r := 1)
    ((oneSupply _ _ _).mpr ((acrossOne _ (fun _ => row W b false false) _ _).mpr
      (crossPrice (zero V W) _ _ _ _)))
  have z := (samePrice (zero V W) (init V W) (seed V a true) (seed W b false) 1).mp u
  omega

end Swap

end F17.FamilyPrices
