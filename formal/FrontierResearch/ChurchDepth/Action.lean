import FrontierResearch.PackageDepth.Result
import FrontierResearch.FamilyPrices.Action

/-! A Church carrier for the positive package body D(X) = F(N(X)). -/
namespace F17.ChurchDepth

open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
open scoped ChargedTests

open FamilyPrices.Fold
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (require ask skip nextNode endAt Jty Hom)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)

variable {R : Type} [Cost R]
variable {W : Web}

def church := Ty.all (.arr (.arr (PackageDepth.Body.D a) a) a)

def event (W : Web) (P : Event W) :=
  B W (D W (C W (D W (H W P))))

def act (s t : Ty) :=
  let x := Ty.var 0
  let y := Ty.var 1
  let ns := PackageDepth.Body.pack (s.liftAt 0)
  let nt := PackageDepth.Body.pack (t.liftAt 0)
  let fs := Ty.arr (T x) (Ty.arr ns x)
  let ft := Ty.arr (T x) (Ty.arr nt x)
  let ss := ((s.liftAt 0).liftAt 0).liftAt 0
  let tt := ((t.liftAt 0).liftAt 0).liftAt 0
  let src := Ty.arr x ss
  let dst := Ty.arr x tt
  let extra := Ty.arr (T x) y
  let sp := EarlierChoice.block ss
  let tp := EarlierChoice.block tt
  let inner := poly ns (dom (.arr sp x) tp
    (poly tp (dom (.arr dst extra) src (cod src x var))))
  poly (PackageDepth.Body.D s) (dom (.arr fs x) ft
    (cod ft (T x) (dom (.arr nt x) ns inner)))

def liftD (s t : Ty) := lam (.arr s t) (act s t 0)

theorem carry (W : Web) (P : Event W) (s t) : carries W P (event W P) (act s t) := by
  exact carryB (carryD (carryC (carryD
    (carryB (carryD (carryB (carryD (carryC (carryVar W P) _ _) _ _) _) _ _) _)
      _ _) _ _) _ _) _

theorem action {P : Event W} (s t) (ξ : Env W.L R) (ρ : Env W.D R)
    {u : Hom (Bag W.D) R} {F} (v : fires W P u F) :
    fires W (event W P) u (ap W.tm (val W (liftD s t) ξ ρ) F) := by
  rw [liftD,ExactResources.lam]
  exact carry W P s t R u ξ (front F ρ) 0 v

def extract := lam church (app (inst (var 0) (.var 0)) (var 1))
def enc := lam (PackageDepth.Body.D church) (gen (lam (.arr (PackageDepth.Body.D (.var 0)) (.var 0))
  (app (var 0) (app (app (liftD church (.var 0)) extract) (var 1)))))
def builder := app (liftD (PackageDepth.Body.D church) church) enc
def dec := lam church (app (inst (var 0) (PackageDepth.Body.D church)) builder)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem typed :
    Has 0 [] enc (.arr (PackageDepth.Body.D church) church) ∧
      Has 0 [] dec (.arr church (PackageDepth.Body.D church)) :=
  ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

theorem ok : church.ok 0 := FiniteSpecialisation.Check.ok rfl

end F17.ChurchDepth
