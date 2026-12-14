import FrontierResearch.FamilyTraces.Switch

/-! Read the permutation in the exact table with one use of the input. The stronger induction hypothesis is stable under new cost coordinates. -/
namespace F17.FamilyTraces
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports)
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
variable {ι : Type} {A B R : ι → Type} [∀ i, Cost (R i)] {w : ι → Web}

open ExactResources (push shift unroll liftV oneSupply zeroSupply)
open ExactResources.Cost
open TraceRelabeling (ask)
open Tm
variable {W : Web} {S : Type} [Cost S] {a : Ty} {f : Tm} {z p q : W.D}

def sends (W : Web) (f : Tm) (p q : W.D) :=
  ∀ (S : Type) [Cost S] (ξ : Env W.L S) (ρ : Env W.D S),
    val W f ξ ρ (ask W p q) 0

theorem sendsSame (W : Web) (a) (p) : sends W (same a) p p := by
  intro S _ ξ ρ
  rw [same,val,ask,unroll]
  rfl

theorem makes {x y : Value W.D S} {i j r} (u : x (ask W p q) i) (v : y p j)
    (e : i + j = r) : ap W.tm x y q r :=
  ⟨single p,i,j,u,(oneSupply _ _ _).mpr v,e⟩

theorem sendsPass {ρ : Env W.D S} {i r} (h : sends W f p q)
    (v : ρ i (ask W q z) r) (a) (ξ : Env W.L S) :
    val W (pass a f (i+1)) ξ ρ (ask W p z) r := by
  rw [pass,val,ask,unroll,val,val,val,val]
  exact makes (i := (r,0)) (j := (0,single p)) (p := q) (by exact ⟨v,rfl⟩)
    (makes (h _ _ _) (j := (0,single p)) rfl (zeroAdd _))
    (Prod.ext (addZero _) (zeroAdd _))

def fork (W : Web) (z p q : W.D) :=
  ask W (ask W p z) (ask W (ask W q z) z)

theorem sendsTurn {s t : W.D} (h : sends W f p q) (k : sends W f s t) (a z) (b : Bool) :
    sends W (turn a f b) (fork W z p s) (if b then fork W z t q else fork W z q t) := by
  intro S _ ξ ρ
  let left := single (ask W q z)
  let right := single (ask W t z)
  let top := single (fork W z p s)
  let l := (((0 : S), (0 : Bag W.D)),left)
  let r := (((0 : S), (0 : Bag W.D)),right)
  cases b <;> simp only [turn,Bool.false_eq_true,if_false,if_true,fork,ask,val,unroll]
  · refine makes (p := ask W s z) (i := (((0,top),left),0)) (j := (((0,0),0),right))
      ?_ ?_ (Prod.ext (addZero _) (zeroAdd _))
    · refine makes (p := ask W p z) (i := (((0,top),0),0)) (j := (l,0)) ?_ ?_
        (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _))
      · exact ⟨⟨rfl,rfl⟩,rfl⟩
      · exact sendsPass (i := 1) h ⟨rfl,rfl⟩ _ _
    exact sendsPass (i := 0) k rfl _ _
  · refine makes (p := ask W s z) (i := (((0,top),0),left)) (j := (r,0))
      ?_ ?_ (Prod.ext (Prod.ext (addZero _) (zeroAdd _)) (addZero _))
    · refine makes (p := ask W p z) (i := (((0,top),0),0)) (j := (((0,0),0),left))
        ?_ ?_ (Prod.ext (addZero _) (zeroAdd _))
      · exact ⟨⟨rfl,rfl⟩,rfl⟩
      · exact sendsPass (i := 0) h rfl _ _
    exact sendsPass (i := 1) k ⟨rfl,rfl⟩ _ _

theorem exactTrace (h : sends W f p q) (k : sends W f q p) : trace W f f p q := by
  refine ⟨h _ _ _,0,?_,rfl⟩
  rw [addZero]
  exact k _ _ _

end F17.FamilyTraces
