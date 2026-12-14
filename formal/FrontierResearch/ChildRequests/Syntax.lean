import FrontierResearch.ChildRequests.Reader

/-! The marked input can occur in a surrounding program any number of times. Within a call it supplies only a finite list of fixed openings to the continuation. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

open Tm

inductive Mode | term | poly

def Letter (W : Web) : Mode → Type
  | .term => W.D
  | .poly => W.L

def slot (W : Web) : (s : Mode) → Slot (Letter W s) W.D
  | .term => W.tm
  | .poly => W.ty

def Parameter : Mode → Type
  | .term => Tm
  | .poly => Ty

def value (W : Web) (ξ : Env W.L R) (ρ : Env W.D R) :
    (s : Mode) → Parameter s → Value (Letter W s) R
  | .term, v => val W v ξ ρ
  | .poly, u => tag u ξ

def give : (s : Mode) → Parameter s → Tm
  | .term, v => lam (.var 0) (app (app (var 1) (var 0)) ((v.liftAt 0).liftAt 0))
  | .poly, u => lam (.var 0) (inst (app (var 1) (var 0)) u)

/-- In the surrounding context already extended by B, with f still to be introduced. -/
def applyList (s : Mode) (u : Tm) : List (Parameter s) → Tm
  | [] => u
  | v::l => applyList s (app u (give s v)) l

def handler (s : Mode) (t : Ty) (u : Tm) (l : List (Parameter s)) :=
  gen (lam t (applyList s (u.liftAt 0) l))

def call (s : Mode) (i : Nat) (a t : Ty) (u : Tm) (l : List (Parameter s)) :=
  app (inst (var i) a) (handler s t u l)

def depends : (s : Mode) → Parameter s → Option Tm
  | .term, v => some v
  | .poly, _ => none

inductive Uses (s : Mode) (n : Nat) : Nat → Tm → Prop where
  | other {i j} : j ≠ i → Uses s n i (var j)
  | app {i f x} : Uses s n i f → Uses s n i x → Uses s n i (app f x)
  | inst {i f a} : Uses s n i f → Uses s n i (inst f a)
  | lam {i a b} : Uses s n (i+1) b → Uses s n i (lam a b)
  | gen {i b} : Uses s n i b → Uses s n i (gen b)
  | read {i a t u l} : Uses s n i u → (∀ v ∈ l, ∀ x, depends s v = some x → Uses s n i x) →
      l.length ≤ n → Uses s n i (call s i a t u l)
  | convert {i b c} : Uses s n i b → Conv b c → Uses s n i c

theorem giveVal (W : Web) (ξ : Env W.L R) (ρ : Env W.D R) (s : Mode) (v : Parameter s) :
    val W (give s v) (shift W.D ξ) (push ρ) = port W (slot W s) (value W ξ ρ s v) := by
  rw [← openedEq]
  cases s with
  | term =>
    change Tm at v
    simp only [give,val,slot,value,opened]
    unfold push front
    rw [ExactResources.upTm,ExactResources.shifted,ExactResources.upTm,ExactResources.shifted]
    rfl
  | poly =>
    change Ty at v
    simp only [give,val,slot,value,opened]
    rw [ExactResources.shiftTag,ExactResources.shiftTag]
    rfl

theorem runVal (W : Web) (ξ : Env W.L R) (ρ : Env W.D R)
    (s : Mode) (u : Tm) (l : List (Parameter s)) :
    val W (applyList s u l) (shift W.D ξ) (push ρ) =
      run W (val W u (shift W.D ξ) (push ρ))
        (l.map fun v => port W (slot W s) (value W ξ ρ s v)) := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => rw [applyList,ih,val,giveVal,List.map_cons,run]

end F17.ChildRequests
