import FrontierResearch.RigidAnswer.Connectives

namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (bot cb ap absD closedAbs constFin closedAp eval finAp)
open Tags.Boundary (finId)

def red (J P : D → Prop) := ∃ f, Closed f ∧ ∀ x, Closed x → (J (ap f x) ↔ P x)
def two (J P : D → Prop) := red J P ∧ red J (fun x => ¬ P x)
def arrow (P Q : D → Prop) (x : D) := ∀ y, Closed y → P y → Q (ap x y)

theorem build {J P : D → Prop} {f : D → D} (u : Tags.Fin f)
    (v : ∀ x, Closed x → Closed (f x)) (w : ∀ x, Closed x → (J (f x) ↔ P x)) :
    red J P := by
  refine ⟨absD f,closedAbs u v, fun x h => ?_⟩
  rw [eval u h]
  exact w x h

/-- Join two subtests on y and x y. Abstract y before x. -/
def branches (E : D) (i : Nat) (f g x : D) :=
  absD fun y => op E i (ap f y) (ap g (ap x y))
theorem inner (E i f g x) :
    Tags.Fin (fun y => op E i (ap f y) (ap g (ap x y))) :=
  opFin E i (finAp (constFin _) finId) (finAp (constFin _) (finAp (constFin _) finId))
theorem outer (E i f g) : Tags.Fin (branches E i f g) :=
  fun x u => opFin E i (constFin (ap f (hull (dom u))))
    (finAp (constFin g) (finAp finId (constFin (hull (dom u))))) x (cod u)
theorem good {E} (c : Closed E) (i f g x) : Closed (branches E i f g x) :=
  closedAbs (inner _ _ _ _ _) fun _ _ => closedAp c _

variable {L : Table} {E : D} {J P Q : D → Prop}
  (m : increasing L) (h : Reflect (answer rules L) J E)
include m h

theorem arrows (p : two J P) (q : two J Q) : two J (arrow P Q) := by
  constructor
  · obtain ⟨f,cf,u⟩ := p.2
    obtain ⟨g,cg,v⟩ := q.1
    apply build (opFin E 2 (outer E 1 f g) (constFin bot)) (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [every m h (good h.closed _ _ _ _)]
    have z (y) (cy : Closed y) :
        J (ap (branches E 1 f g x) y) ↔ (P y → Q (ap x y)) := by
      rw [branches,eval (inner _ _ _ _ _) cy,either m h (closedAp cf _) (closedAp cg _),
          u y cy,v _ (closedAp cx _)]
      constructor
      · rintro (s|s) w
        · exact (s w).elim
        · exact s
      · intro s
        exact (Classical.em (P y)).elim (fun w => .inr (s w)) Or.inl
    exact forall_congr' (fun y => forall_congr' (z y))
  · obtain ⟨f,cf,u⟩ := p.1
    obtain ⟨g,cg,v⟩ := q.2
    apply build (opFin E 3 (outer E 0 f g) (constFin bot)) (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [someArg m h (good h.closed _ _ _ _)]
    have z (y) (cy : Closed y) :
        J (ap (branches E 0 f g x) y) ↔ P y ∧ ¬ Q (ap x y) := by
      rw [branches,eval (inner _ _ _ _ _) cy,both m h (closedAp cf _) (closedAp cg _),
          u y cy,v _ (closedAp cx _)]
    constructor
    · rintro ⟨y,cy,j⟩ pass
      exact ((z _ cy).mp j).2 (pass y cy ((z _ cy).mp j).1)
    · intro fail
      apply Classical.byContradiction
      intro none
      exact fail fun y cy py => Classical.byContradiction fun bad =>
        none ⟨y,cy,(z _ cy).mpr ⟨py,bad⟩⟩

end F17.RigidAnswer
