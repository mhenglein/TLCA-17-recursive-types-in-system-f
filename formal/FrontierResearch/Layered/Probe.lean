import FrontierResearch.Layered.Reply
import FrontierResearch.FiniteSelectors.Spine

namespace F17.Layered
open Pure.Model
open Tags (ap absD bot cb cp codes constFin closedAbs closedAp eval Can)
open Tags.Boundary (finId)
open Diagonal (code key)
open FiniteSelectors (sel shape)

/-- Inject arbitrary descriptions into closed tags of arrow shape. -/
def label : Ty → Ty
  | .var i => sel i
  | .arr a b => .arr (.arr (sel 0) (label a)) (label b)
  | .all b => .arr (sel 0) (label b)

def stamp (t) := Ty.arr (sel 0) (label t)
theorem stampOk (t) : (stamp t).ok 0 := by
  refine ⟨(shape 0).1,?_⟩
  change Ty.ok 0 (label t)
  induction t with
  | var i => exact (shape i).1
  | arr a b p q => exact ⟨⟨(shape _).1,p⟩,q⟩
  | all b p => exact ⟨(shape _).1,p⟩

theorem inj {t u} (e : stamp t = stamp u) : t = u := by
  have h := (Ty.arr.inj e).2
  clear e
  change label t = label u at h
  induction t generalizing u with
  | var i =>
    cases u with
    | var j => exact congrArg Ty.var (FiniteSelectors.injective h)
    | _ => contradiction
  | arr a b p q =>
    cases u with
    | arr c d => exact congr (congrArg Ty.arr (p (Ty.arr.inj (Ty.arr.inj h).1).2)) (q (Ty.arr.inj h).2)
    | all d => have e := (Ty.arr.inj h).1; contradiction
    | var _ => contradiction
  | all b p =>
    cases u with
    | arr c d => have e := (Ty.arr.inj h).1; contradiction
    | all d => exact congrArg Ty.all (p (Ty.arr.inj h).2)
    | var _ => contradiction

theorem notLarge (t : Ty) : t ≠ large t := by
  intro e
  have eq := congrArg sizeOf e
  simp [large] at eq
  omega

def forward := absD fun x => absD fun _ => x
theorem forwards : Tags.Fin (fun x => absD fun _ => x) :=
  fun x z => finId x (cod z)
theorem cf : Closed forward :=
  closedAbs forwards fun _ u => closedAbs (constFin _) fun _ _ => u

def gate (t : Ty) (x y : D) : D := fun z =>
  x (Tags.token 0) ∧ y (key (stamp t)) ∧ forward z
def probe (t) := absD fun x => absD (gate t x)
theorem one t : Tags.Fin (fun x => absD (gate t x)) := by
  intro x z h
  obtain ⟨l,b,f⟩ := finId x _ h.1
  exact ⟨l,b,fun y p => ⟨f y p,h.2⟩⟩
theorem two t x : Tags.Fin (gate t x) := by
  intro y z h
  obtain ⟨l,b,f⟩ := finId y _ h.2.1
  exact ⟨l,b,fun w p => ⟨h.1,f w p,h.2.2⟩⟩
theorem probeClosed t : Closed (probe t) :=
  closedAbs (one t) fun x _ => closedAbs (two t x) fun _ _ _ _ e u =>
    ⟨u.1,u.2.1,cf e u.2.2⟩

theorem picks (t i a) :
    run (probe t) (codes.get i) (code a) =
      if i = 1 ∧ a = stamp t then forward else bot := by
  rw [run,probe,eval (one t) (codes.valid i),eval (two t _) (show Closed (code a) from cp _)]
  funext z
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact propext ⟨fun p => p.2.2,fun v => ⟨Ent.refl,Ent.refl,v⟩⟩
  · next h =>
    exact propext ⟨fun u => False.elim (h ⟨Tags.privateToken u.1,(Diagonal.hit _ _).mp u.2.1⟩),
      fun e => False.elim e⟩

theorem give {x y} (cx : Closed x) (cy : Closed y) : run forward x y = x := by
  rw [run,forward,eval forwards cx,eval (constFin _) cy]

end F17.Layered
