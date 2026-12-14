import FrontierResearch.FamilyPrices.Order

/-! Two individually invertible tables at (I → I) → (I → I) → I, with I the polymorphic identity type. -/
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

def G (W : Web) (z) := require W 0 (ask W z z)
def B (W : Web) (z) (b : Bool) :=
  if b then ask W (G W z) (G W z) else skip W (G W z)
def line (W : Web) (z) (b : Bool) := ask W (B W z b) (ask W (B W z (!b)) (G W z))
def seed (W : Web) (z) (b : Bool) := if b then skip W z else ask W z z
def row (W : Web) (z) (b after : Bool) := line W (seed W z b) (b || after)

theorem distinct (W : Web) (z t) (i j) : row W z true i ≠ row W t false j := by
  intro h
  have e := congrArg (fun x => W.tm.arg (W.tm.result
    (W.ty.result (W.tm.result (W.tm.result x))))) h
  simp only [row,line,G,seed,require,ask,skip,Slot.right,Slot.left,if_true,
    Bool.false_eq_true,if_false] at e
  exact ExactResources.singleNe _ e.symm

theorem commutes (m : Link V W) (z b i) :
    m.term (row V z b i) = row W (m.term z) b i := by
  cases b <;> cases i <;> simp [row,line,B,G,seed,require,ask,skip,m.arrow,m.poly,
    TraceRelabeling.imageOne,TraceRelabeling.imageNil,TraceRelabeling.flatNil]

open Tm
def flip := lam (pair I) (lam (Kt I) (lam (Kt I)
  (app (app (var 2) (var 0)) (var 1))))

theorem iso : Embeds 0 (pair I) (pair I) flip flip := by
  have k := FamilyTraces.ko io
  have a : Has 0 [] flip (.arr (pair I) (pair I)) := .lam (po io) (.lam k (.lam k
    (.app (.app (.var (a := pair I) rfl) (.var rfl)) (.var rfl))))
  refine ⟨po io,po io,a,a,?_⟩
  unfold LeftInv flip
  apply Conv.trans (FiniteSpecialisation.Check.norm 14
    (app flip (app flip (var 0)))).property
  apply Conv.trans _ (Conv.eta (Kt I) (var 0))
  exact Conv.lam _ (Conv.eta (Kt I) (app (var 1) (var 0)))

theorem sends (W : Web) (z) (b : Bool) :
    FamilyTraces.sends W flip (line W z b) (line W z (!b)) := by
  intro S _ ξ ρ
  simp only [flip,line,ask,val,ExactResources.unroll,Bool.not_not]
  let l := single (line W z b)
  let a := single (B W z b)
  let c := single (B W z (!b))
  refine FamilyTraces.makes (p := B W z (!b)) (i := (((0,l),0),a)) (j := (((0,0),c),0)) ?_ ?_
    (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _))
  · exact FamilyTraces.makes (p := B W z b) (i := (((0,l),0),0)) (j := (((0,0),0),a))
      ⟨⟨rfl,rfl⟩,rfl⟩ rfl (Prod.ext (addZero _) (zeroAdd _))
  exact ⟨rfl,rfl⟩

def program (b : Bool) := if b then FamilyTraces.same (pair I) else flip

theorem separate (b : Bool) :
    Embeds 0 (pair I) (pair I) (program b) (program b) ∧
    ∀ (W : Web) z, trace W (program b) (program b) (row W z b false) (row W z b true) := by
  cases b
  · refine ⟨iso,fun W z => FamilyTraces.exactTrace (sends W _ false) (sends W _ true)⟩
  refine ⟨FamilyTraces.sameIso (po io),fun W z => ?_⟩
  exact FamilyTraces.exactTrace (FamilyTraces.sendsSame W _ _) (FamilyTraces.sendsSame W _ _)

end Swap

end F17.FamilyPrices
