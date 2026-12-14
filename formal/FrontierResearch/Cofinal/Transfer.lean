import FrontierResearch.Cofinal.Policy

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! The hidden predicate of an iterator can be reduced to the outputs
of its reader. This leaves the entire iterator test unchanged. -/

def image (r : D) : Can where
  holds x := x = bot ∨ ∃ i y, Closed y ∧ x = see codes r i y
  base := .inl rfl

theorem smallImage {r} (cr : Closed r) : Small (image r) := by
  refine ⟨fun i => see codes r i top,fun i =>
    ⟨closedAp (closedAp cr _) _, .inr ⟨i,top,topClosed,rfl⟩⟩,?_⟩
  rintro x _ (rfl|⟨i,y,_,rfl⟩)
  · exact ⟨0,fun _ e => False.elim e⟩
  exact ⟨i,(sub.refl _).app (fun _ _ => trivial)⟩

variable {j i : Nat} {π : Assignment} {x : D}

theorem reader (t) (h : ∀ u, low t π u → holds j t π u) :
    low (P t) π x → holds j (P t) π x := by
  intro p k Y _ y cy py
  rw [weaken]
  apply h
  have v := p k trivial Y y cy py
  rw [Tags.weaken] at v
  exact v

theorem allInputs (h : holds j (P (.var i)) π x) :
    low (P (.var i)) π x := by
  intro k _ Y y cy _
  exact h k total (fun _ => smallTotal) y cy trivial

theorem iter (h : low (FiniteSpecialisation.Joint.K (.var i)) π x) :
    holds j (FiniteSpecialisation.Joint.K (.var i)) π x := by
  intro k Y _ f cf pf r cr pr
  exact h k trivial Y f cf pf r cr (allInputs pr)

theorem iterBack (h : holds j (FiniteSpecialisation.Joint.K (.var i)) π x) :
    low (FiniteSpecialisation.Joint.K (.var i)) π x := by
  intro k _ X f cf pf r cr pr
  apply h k (image r) (fun _ => smallImage cr) f cf _ r cr
  · intro l Y _ y cy _
    exact Or.inr ⟨l,y,cy,rfl⟩
  rintro z cz (rfl|⟨l,y,cy,rfl⟩)
  · exact pf bot cb X.base
  exact pf _ cz (pr l trivial total y cy trivial)

theorem op (h : low (FiniteSpecialisation.Joint.L (.var i)) π x) :
    holds j (FiniteSpecialisation.Joint.L (.var i)) π x := by
  intro r cr pr s cs ps
  exact h r cr (allInputs pr) s cs fun y cy py => ps _ cy (iter py)

theorem opBack (h : holds j (FiniteSpecialisation.Joint.L (.var i)) π x) :
    low (FiniteSpecialisation.Joint.L (.var i)) π x := by
  intro r cr pr s cs ps
  exact h r cr (reader _ (fun _ p => p) pr) s cs fun y cy py => ps _ cy (iterBack py)

theorem package (h : low (Q (.var i)) π x) : holds j (Q (.var i)) π x := by
  intro k X _ f cf pf g cg pg l cl pl
  exact h k trivial X f cf pf g cg pg l cl (opBack pl)

theorem handlerBack (h : holds j (H (.var i)) π x) : low (H (.var i)) π x := by
  intro q cq pq
  exact h q cq (package pq)

theorem child (h : low N π x) : holds j N π x := by
  intro k X _ h' c p
  exact h k trivial X h' c (handlerBack p)

theorem input (h : low (P N) π x) : holds j (P N) π x :=
  reader N (fun _ p => child p) h

end F17.Cofinal
