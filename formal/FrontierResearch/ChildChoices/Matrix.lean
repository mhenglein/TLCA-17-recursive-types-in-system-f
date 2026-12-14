import FrontierResearch.ChildChoices.Menu

/-! An arbitrary binary relation of possible child requests. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)

variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}

abbrev Matrix := Node → SetD
def diag : Matrix := fun i => one i
def rows (Y : SetD) : Matrix := fun _ => Y
noncomputable def column (x : Node) := leaf (stamp x)

noncomputable def point (t : Ty) (i y : Node) :=
  ask forest i (copy t y)
noncomputable def gate (t : Ty) (i y : Node) :=
  forest.ty.code (single (markAt i)) (forest.tm.code (single (point t i y))
    (forest.tm.code 0 (forest.tm.code 0 (column i))))
noncomputable def source (t : Ty) (i y : Node) :=
  forest.ty.code 0 (forest.tm.code (single (gate t i y)) (column i))
noncomputable def input (t : Ty) (B : Matrix) : SetD :=
  fun z => ∃ i y, B i y ∧ z = source t i y
noncomputable def first (t : Ty) (B : Matrix) : SetD :=
  fun z => ∃ i y, B i y ∧ z = point t i y
noncomputable def gates (t : Ty) (B : Matrix) : SetD :=
  fun z => ∃ i y, B i y ∧ z = gate t i y

def targets (B : Matrix) (S : SetD) : SetD := fun y => ∃ i, S i ∧ B i y
def active (B : Matrix) : SetD := fun i => ∃ y, B i y
def picks (B : Matrix) (r : Node → Node) := ∀ i, B i (r i)
def graph (r : Node → Node) : Matrix := fun i => one (r i)
def part (B C : Matrix) := ∀ i y, B i y → C i y

variable {B C : Matrix} {r : Node → Node}

theorem columnEq (h : column x = column y) : x = y :=
  inject (congrArg Prod.fst h)

theorem imageAt (t B S) : call (first t B) S = up t (targets B S) := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨i,y,w,e⟩,u⟩
    obtain ⟨rfl,r⟩ := codeEq forest.tm e
    exact ⟨_,⟨i,(fitsOne _ _).mp u,w⟩,r⟩
  rintro ⟨y,⟨i,h,w⟩,rfl⟩
  exact ⟨_,⟨i,y,w,rfl⟩,(fitsOne _ _).mpr h⟩

theorem gateOut {L j u p} :
    out (gates t B) L j u p (column x) ↔
      L (markAt x) ∧ ∃ y, B x y ∧ j (point t x y) := by
  constructor
  · rintro ⟨b,⟨c,⟨d,⟨k,⟨i,y,w,h⟩,e⟩,l⟩,_⟩,_⟩
    obtain ⟨rfl,h1⟩ := codeEq forest.ty h
    obtain ⟨rfl,h2⟩ := codeEq forest.tm h1
    have a := columnEq (codeEq forest.tm (codeEq forest.tm h2).2).2
    subst i
    exact ⟨(fitsOne _ _).mp e,y,w,(fitsOne _ _).mp l⟩
  rintro ⟨e,y,w,k⟩
  exact ⟨_,⟨_,⟨_,⟨single _,⟨x,y,w,rfl⟩,(fitsOne _ _).mpr e⟩,
    (fitsOne _ _).mpr k⟩,fitsEmpty _⟩,fitsEmpty _⟩

theorem entry {L g} :
    call (atType (input t B) L) g z ↔
      ∃ i y, B i y ∧ z = column i ∧ g (gate t i y) := by
  constructor
  · rintro ⟨k,⟨l,⟨i,y,h,r⟩,_⟩,v⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty r).2
    exact ⟨i,y,h,u,(fitsOne _ _).mp v⟩
  rintro ⟨i,y,h,rfl,v⟩
  exact ⟨_,⟨0,⟨i,y,h,rfl⟩,fitsEmpty _⟩,(fitsOne _ _).mpr v⟩

def missing : Test where
  holds Y := ¬ ∀ x, Y (column x)
  empty h := h (leaf 0)
  smaller e h p := h (fun x => e _ (p x))

end F17.ChildChoices
