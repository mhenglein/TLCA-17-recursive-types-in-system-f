import FrontierResearch.RigidAnswer.Oracle

/-! Use the very same encoder to test the parameter, its complement,
and one round of a game on the unknown carrier predicate. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can bot cb ap cp absD closedAbs constFin closedAp eval finAp)
open Tags.Boundary (finId)
open ExactStep (record finite)
open Halving (packClosed)

def game (E z : D) := ap E (absD (ask z))
def yes (E z : D) := ap E (constD z)
def no (E z : D) := ap E (absD (neg z))

theorem closedRec (t : Ty) {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    Closed (record (code t) x y z) :=
  packClosed (packClosed (cp (key t)) a) (packClosed b c)
theorem askFin (z) : Tags.Fin (ask z) :=
  finite (constFin _) (constFin _) finId (constFin _)
theorem moveFin (z y) : Tags.Fin (move z y) :=
  finite (constFin _) (constFin _) (constFin _) finId
theorem negFin (z) : Tags.Fin (neg z) :=
  finite (constFin _) (constFin _) finId (constFin _)
theorem gameFin (E) {z} (h : Tags.Fin z) : Tags.Fin (fun x => game E (z x)) :=
  finAp (constFin _) fun x u => finite (constFin _) h (constFin (hull (dom u))) (constFin _) x (cod u)
theorem yesFin (E) {z} (h : Tags.Fin z) : Tags.Fin (fun x => yes E (z x)) :=
  finAp (constFin _) fun x u => h x (cod u)
theorem noFin (E) {z} (h : Tags.Fin z) : Tags.Fin (fun x => no E (z x)) :=
  finAp (constFin _) fun x u => finite (constFin _) h (constFin (hull (dom u))) (constFin _) x (cod u)

variable {R : Rule} {L : Table} {E z : D} {J : D → Prop}
  (m : increasing L) (h : Reflect (answer R L) J E)
include m h

theorem play (cz : Closed z) :
    J (game E z) ↔ ∀ y, Closed y → ∃ x, Closed x ∧ J x ∧ R z y x := by
  have c : Closed (absD (ask z)) :=
    closedAbs (askFin z) fun _ k => closedRec _ cz k cb
  rw [game, h.law _ c]
  constructor
  · intro pass y cy
    have d : Closed (reply z y) :=
      closedAbs (moveFin _ _) fun _ k => closedRec _ cz cy k
    apply Classical.byContradiction
    intro miss
    have ok : (answer R L).holds (ap (absD (ask z)) (reply z y)) := by
      apply pass _ d
      intro x cx j
      rw [reply, eval (moveFin _ _) cx, unfoldAnswer R m, moveView]
      exact fun r => miss ⟨x,cx,j,r⟩
    rw [eval (askFin z) d, unfoldAnswer R m, askView] at ok
    exact ok ⟨y,cy,rfl⟩
  · intro pass k ck good
    rw [eval (askFin z) ck, unfoldAnswer R m, askView]
    rintro ⟨y,cy,rfl⟩
    obtain ⟨x,cx,j,r⟩ := pass y cy
    have u := good _ cx j
    rw [reply,eval (moveFin _ _) cx,unfoldAnswer R m, moveView] at u
    exact u r

theorem negative (cz : Closed z) :
    J (no E z) ↔ ¬ (answer R L).holds z := by
  have c : Closed (absD (neg z)) :=
    closedAbs (negFin z) fun _ k => closedRec _ cz k cb
  rw [no,h.law _ c]
  constructor
  · intro pass a
    have d : Closed (constD z) := closedAbs (constFin _) fun _ _ => cz
    have ok : (answer R L).holds (ap (absD (neg z)) (constD z)) := by
      apply pass _ d
      intro x cx _
      rwa [constD, eval (constFin _) cx]
    rw [eval (negFin z) d, unfoldAnswer R m, negView] at ok
    exact ok rfl
  · intro bad k ck good
    rw [eval (negFin z) ck,unfoldAnswer R m,negView]
    rintro rfl
    have u := good bot cb h.base
    rw [constD,eval (constFin _) cb] at u
    exact bad u

omit m in
theorem positive (cz : Closed z) :
    J (yes E z) ↔ (answer R L).holds z := by
  rw [yes,h.law (constD z) (closedAbs (constFin _) (fun _ _ => cz))]
  constructor
  · intro pass
    have v := pass bot cb (fun x _ _ => by rw [Tags.apBot]; exact (answer R L).base)
    rwa [constD,eval (constFin _) cb] at v
  · intro a k ck _
    rwa [constD,eval (constFin _) ck]

end F17.RigidAnswer
