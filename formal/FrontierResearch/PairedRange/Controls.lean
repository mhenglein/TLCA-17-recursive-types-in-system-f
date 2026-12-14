import FrontierResearch.PairedRange.Slots

namespace F17.PairedRange
open Pure.Model Tm FiniteSpecialisation
open Layered (add seed large name Good)
open Tags (bot codes cb)

def tags : Env := fun _ => codes.get 2
def env : Env := push FixedPrefix.Separation.read (fun _ => bot)
def old := [Joint.H (.var 1), Joint.L a]
def late := [Joint.H a, Joint.L a]
def localRead := lam (Joint.Q a) (Joint.call (var 0) a Joint.identA Joint.identA (var 2))
def tests := add (name (large a)) seed

theorem validOld : Good tests old tags env := by
  refine ⟨fun _ => codes.valid 2, (show Valid (fun _ => bot) from fun _ => cb).pushD
    FixedPrefix.Separation.sample.legal,fun _ => ⟨2,trivial,rfl⟩,?_⟩
  intro i t e
  cases i with
  | zero =>
    simp [old] at e
    subst t
    exact FixedPrefix.Separation.passes (seed 0) seed
  | succ => exact Tags.basic _ _ _ _

theorem validLate : Good tests late tags env := by
  refine ⟨validOld.g,validOld.r,validOld.l,?_⟩
  intro i t e
  cases i with
  | zero =>
    simp [late] at e
    subst t
    exact FixedPrefix.Separation.passes (name (large a)) seed
  | succ => exact Tags.basic _ _ _ _

theorem fitsOld : Fits seed old env := by
  intro i t e
  cases i with
  | zero =>
    simp [old] at e
    subst t
    exact Slot.handler 0 _
  | succ => exact .silent _

theorem controls :
    Good tests old tags env ∧ Fits seed old env ∧
    Has 2 old localRead (Joint.H a) ∧ Tags.val localRead tags env ≠ FixedPrefix.Separation.read ∧
    Good tests late tags env ∧ ¬ Fits seed late env ∧
    Has 2 late (var 0) (Joint.H a) ∧ Tags.val (var 0) tags env = FixedPrefix.Separation.read := by
  have h : Has 2 old localRead (Joint.H a) := Check.sound rfl
  have l : Has 2 late (var 0) (Joint.H a) := .var rfl
  refine ⟨validOld,fitsOld,h,miss (j := 0) h validOld fitsOld rfl,validLate,?_,l,rfl⟩
  intro s
  exact miss (j := 0) l validLate s rfl rfl

end F17.PairedRange
