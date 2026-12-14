import FrontierResearch.Layered.Criterion
import FrontierResearch.LivePackage.Term

/-! The lower interpretation rules out a handler that would split
the predicate of maps from A to accessible trees through A. -/
namespace F17.Layered
open Pure.Model
open Tags (ap absD bot cb cp Can codes constFin finAp closedAbs closedAp eval extendAt)
open Tags.Boundary (finId)
open Joins (identity)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (H Q)

def large (t : Ty) := Ty.arr t (.var 0)

def diagonal (d : D → D) (x : D) := Diagonal.grow (ap (d x) x)

theorem diagFin {d} (f : Tags.Fin d) : Tags.Fin (diagonal d) :=
  Halving.packFin (constFin Fibre.hi) (fun x z => finAp f finId x (cod (cod z)))

theorem diagClosed {d} (f : Tags.Fin d) (cd : ∀ x, Closed x → Closed (d x)) : Closed (absD (diagonal d)) :=
  closedAbs (diagFin f) (fun x cx => Halving.packClosed (cp _)
    (closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => closedAp
      (cd x cx) _))))

theorem noSplit {t : Ty} {e : D} {d : D → D}
    (ce : Closed e) (fd : Tags.Fin d) (cd : ∀ x, Closed x → Closed (d x))
    (into : ∀ x, Closed x → (name (large t)).holds x → (name t).holds (ap e x))
    (back : ∀ x, Closed x → (name t).holds x → (name (large t)).holds (d x))
    (split : ∀ x, Closed x → d (ap e x) = x) : False := by
  let z := absD (diagonal d)
  have cz : Closed z := diagClosed fd cd
  have hz : (name (large t)).holds z := by
    intro x cx px
    unfold z
    rw [eval (diagFin fd) cx]
    exact Diagonal.builds (back x cx px x cx px)
  have hx := into z cz hz
  have c : Closed (ap e z) := closedAp ce _
  have pass : Diagonal.answer.holds (ap z (ap e z)) := hz _ c hx
  apply Diagonal.noFix pass
  exact (eval (diagFin fd) c).trans (by unfold diagonal; rw [split z cz])

def constant (x : D) := absD fun _ => absD fun _ => absD fun _ => absD fun _ => x
theorem constClosed {x} (c : Closed x) : Closed (constant x) :=
  closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ => c

theorem constPass {A : Can} {x} (p : A.holds x) (π) :
    low (Q a) (extendAt 0 A π) (constant x) := by
  intro i _ q f cf _ g cg _ z cz _
  rw [constant,eval (constFin _) (codes.valid _),eval (constFin _) cf,
    eval (constFin _) cg,eval (constFin _) cz]
  exact p

def out (q : D) := ap (ap (ap (ap q bot) identity) identity) bot
def read := absD out
theorem outFin : Tags.Fin out :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)
theorem readClosed : Closed read :=
  closedAbs outFin (fun _ h => closedAp (closedAp (closedAp (closedAp h _) _) _) _)

theorem readPass (A : Can) (π) : low (H a) (extendAt 0 A π) read := by
  intro q cq h
  rw [read,eval outFin cq]
  have id : ∀ x, Closed x → A.holds x → A.holds (ap identity x) := by
    intro x cx px; rw [identity,eval finId cx]; exact px
  exact h 0 trivial A _ Joins.ci id _ Joins.ci id bot cb (Tags.basic _ _ _ _)

theorem readAt {x} (c : Closed x) : ap read (constant x) = x := by
  rw [read,eval outFin (constClosed c),out,constant,eval (constFin _) cb,
    eval (constFin _) Joins.ci,eval (constFin _) Joins.ci,eval (constFin _) cb]

theorem readLive : read ≠ bot := by
  intro e
  have h := readAt (show Closed Fibre.hi from cp _)
  rw [e,Tags.apBot] at h
  exact (show bot .ground from h.symm ▸ (show Fibre.hi .ground from Ent.refl))

end F17.Layered
