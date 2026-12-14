import FrontierResearch.FamilyPrices.Motion

/-! The action has a positive child occurrence reached by passing through two arrow domains. -/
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

variable {P Q : Event W} {f : Nat → Tm}

theorem carryC (h : carries W P Q f) (s l) : carries W P (C W Q) (cod s l f) := by
  intro R _ u ξ ρ i v a b k e
  cases e with
  | @move x y k j g =>
    rw [cod,val,ask,unroll,val,unroll,val,val,val,val]
    have m := h _ (up W.D (up W.D u)) (shift W.D (shift W.D ξ)) (push (push ρ))
      (i+2) (higher (higher v _) _)
    refine makes (p := x) (i := ((u.act k,0),0)) (j := ((0,single (W.tm.code j x)),j))
      (m _ _ _ g) ?_ (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (zeroAdd _))
    exact ⟨j,((0,single (W.tm.code j x)),0),(0,j),⟨rfl,rfl⟩,(freshCost _ _).mpr rfl,
      Prod.ext (addZero _) (zeroAdd _)⟩

theorem carryB (h : carries W P Q f) (s) : carries W P (B W Q) (poly s f) := by
  intro R _ u ξ ρ i v a b k e
  cases e with
  | @move x y k j g =>
    rw [poly,val,ask,unroll,val,unroll,val,val,val]
    have m := h _ (up W.L (up W.D u)) (push (shift W.D ξ)) (shift W.L (push ρ))
      (i+1) (higher (higher v _) _)
    refine makes (p := x) (i := ((u.act k,0),0)) (j := ((0,single (W.ty.code j x)),j))
      (m _ _ _ g) ?_ (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (zeroAdd _))
    exact ⟨j,((0,single (W.ty.code j x)),0),(0,j),⟨rfl,rfl⟩,(freshCost _ _).mpr rfl,
      Prod.ext (addZero _) (zeroAdd _)⟩

def act (s t : Ty) :=
  let x := Ty.var 0
  let y := Ty.var 1
  let a := (s.liftAt 0).liftAt 0
  let b := (t.liftAt 0).liftAt 0
  let src := Ty.arr x a
  let dst := Ty.arr x b
  let extra := Ty.arr (.arr x y) (.arr (F17.P x) y)
  let sp := RAlg (s.liftAt 0) x
  let tp := RAlg (t.liftAt 0) x
  poly (T s) (dom (.arr sp x) tp
    (poly tp (dom (.arr dst extra) src (cod src x var))))

theorem carry (W : Web) (P : Event W) (s t) : carries W P (H W P) (act s t) :=
  carryB (carryD (carryB (carryD (carryC (carryVar W P) _ _) _ _) _) _ _) _

def liftH (s t : Ty) := lam (.arr s t) (act s t 0)

theorem action {P : Event W} (s t) (ξ : Env W.L R) (ρ : Env W.D R)
    {u : Hom (Bag W.D) R} {F} (v : fires W P u F) :
    fires W (H W P) u (ap W.tm (val W (liftH s t) ξ ρ) F) := by
  rw [liftH,ExactResources.lam]
  exact carry W P s t R u ξ (front F ρ) 0 v

def extract := lam Jty (app (inst (var 0) (.var 0)) (var 1))
def enc := lam (T Jty) (gen (lam (.arr (T (.var 0)) (.var 0))
  (app (var 0) (app (app (liftH Jty (.var 0)) extract) (var 1)))))
def builder := app (liftH (T Jty) Jty) enc
def dec := lam Jty (app (inst (var 0) (T Jty)) builder)

set_option maxHeartbeats 1000000
theorem typed :
    Has 0 [] enc (.arr (T Jty) Jty) ∧ Has 0 [] dec (.arr Jty (T Jty)) :=
  ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

end Fold

end F17.FamilyPrices
