import FrontierResearch.SubstitutedReply.Handler
import FrontierResearch.LivePackage.Term

namespace F17.SubstitutedReply
open Tm FiniteSpecialisation
open FiniteSpecialisation.Joint (H N expQ)
open FiniteSpecialisation.Joint.Live (reply)
open Layered (ΓD)

-- Z and B both depend on D, including on the negative side of an arrow.
def useTypes (A : Ty) : Types
  | 0 => a
  | 3 => A
  | _ => .arr a a

def rest (A) := ΓD.map (onTy (useTypes A))

def diagonal : Terms
  | 4 => var 2
  | 10 => var 1
  | 1 | 2 => lam a (var 0)
  | 9 => var 0
  | i => var (i+3)

def regular : Terms := fun i => if i = 4 then var 2 else if i = 10 then var 1 else var (i+3)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem exampleInputs : Inputs 0 (rest I) (useTypes I) regular := by
  refine ⟨rfl,⟨I,rfl⟩,rfl,rfl,?_⟩
  intro i t e
  have hi : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases e; exact Check.sound rfl

theorem sameInputs : ∀ i t, ΓD[i]? = some t →
    Has 1 (target (rest a)) (diagonal i) (onTy (useTypes a) t) := by
  intro i t e
  have hi : i < 11 := (List.getElem?_eq_some_iff.mp e).choose
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => cases e; exact Check.sound rfl

def apart := subst (useTypes I) regular reply
def together := subst (useTypes a) diagonal reply

theorem controls :
    Has 4 ΓD reply (H a) ∧
    Has 1 (target (rest I)) apart (H a) ∧ Has 1 (target (rest I)) (var 0) (H a) ∧
    ¬ Conv apart (var 0) ∧
    Has 1 (target (rest a)) together (H a) ∧ Has 1 (target (rest a)) (var 0) (H a) ∧
    Conv together (var 0) := by
  have ht : Has 4 ΓD reply (H a) := Check.sound rfl
  refine ⟨ht,Check.sound rfl,.var rfl,miss exampleInputs ht,Check.sound rfl,.var rfl,?_⟩
  apply Conv.trans (Check.norm 24 together).property
  exact (arrowE (Joint.Q a) expQ same (var 0)).property

end F17.SubstitutedReply
