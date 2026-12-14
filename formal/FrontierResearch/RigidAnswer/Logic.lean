import FrontierResearch.RigidAnswer.Connectives

/-! First-order formulas over closed graphs with any finite collection
of predicates increasing in the answer. Variables are packed as one graph.
An atom may inspect the entire tuple by an arbitrary external relation. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (Can bot cb ap cp closedAp absD closedAbs constFin finAp eval)
open Tags.Boundary (finId)
open Halving (pack packFin packClosed)

def red (J P : D → Prop) := ∃ f, Closed f ∧ ∀ x, Closed x → (J (ap f x) ↔ P x)
def two (J P : D → Prop) := red J P ∧ red J (fun x => ¬ P x)
theorem build {J P : D → Prop} {f : D → D} (u : Tags.Fin f)
    (v : ∀ x, Closed x → Closed (f x)) (w : ∀ x, Closed x → (J (f x) ↔ P x)) :
    red J P := by
  refine ⟨absD f,closedAbs u v, fun x h => ?_⟩
  rw [eval u h]
  exact w x h

abbrev Family := Can → D → Prop
def up (P : Family) := ∀ {a b}, sub a b → ∀ x, P a x → P b x

inductive Formula : Family → Prop where
  | atom {P} : up P → Formula P
  | imp {P Q} : Formula P → Formula Q → Formula (fun a x => P a x → Q a x)
  | all {P} : Formula P → Formula (fun a x => ∀ y, Closed y → P a (pack x y))
  | equiv {P Q} : Formula P → (∀ a x, Closed x → (P a x ↔ Q a x)) → Formula Q

theorem two.congr {J P Q} (t : two J P) (s : ∀ x, Closed x → (P x ↔ Q x)) :
    two J Q := by
  obtain ⟨⟨f,c,u⟩,⟨g,d,v⟩⟩ := t
  exact ⟨⟨f,c,fun x w => (u x w).trans (s x w)⟩,
    ⟨g,d,fun x w => (v x w).trans (not_congr (s x w))⟩⟩

def sectionD (f x : D) := absD fun y => ap f (pack x y)
theorem sectionFin (f : D) : Tags.Fin (sectionD f) :=
  fun x u => finAp (constFin f) (packFin finId (constFin (hull (dom u)))) x (cod u)
theorem sectionClosed {f} (cf : Closed f) (x) : Closed (sectionD f x) :=
  closedAbs (finAp (constFin _) (packFin (constFin _) finId)) fun _ _ => closedAp cf _
theorem sectionAt {x y : D} (f) (cy : Closed y) :
    ap (sectionD f x) y = ap f (pack x y) :=
  eval (finAp (constFin _) (packFin (constFin _) finId)) cy

section
variable {L : Table} {E : D} {J P Q : D → Prop}
  (m : increasing L) (h : Reflect (answer rules L) J E)
include m h

theorem implication (p : two J P) (q : two J Q) : two J (fun x => P x → Q x) := by
  constructor
  · obtain ⟨f,cf,u⟩ := p.2
    obtain ⟨g,cg,v⟩ := q.1
    apply build (opFin E 1 (finAp (constFin f) finId) (finAp (constFin g) finId))
      (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [either m h (closedAp cf _) (closedAp cg _),u x cx,v x cx]
    exact ⟨fun r w => r.resolve_left (fun n => n w),
      fun r => (Classical.em (P x)).elim (fun w => .inr (r w)) Or.inl⟩
  · obtain ⟨f,cf,u⟩ := p.1
    obtain ⟨g,cg,v⟩ := q.2
    apply build (opFin E 0 (finAp (constFin f) finId) (finAp (constFin g) finId))
      (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [both m h (closedAp cf _) (closedAp cg _),u x cx,v x cx]
    exact ⟨fun w r => w.2 (r w.1), fun s =>
      ⟨Classical.byContradiction fun n => s fun p => (n p).elim, fun r => s fun _ => r⟩⟩

theorem quantify (p : two J P) : two J (fun x => ∀ y, Closed y → P (pack x y)) := by
  constructor
  · obtain ⟨f,cf,u⟩ := p.1
    apply build (opFin E 2 (sectionFin f) (constFin bot)) (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [every m h (sectionClosed cf _)]
    refine forall_congr' fun y => forall_congr' fun cy => ?_
    rw [sectionAt f cy, u _ (packClosed cx cy)]
  · obtain ⟨f,cf,u⟩ := p.2
    apply build (opFin E 3 (sectionFin f) (constFin bot)) (fun _ _ => closedAp h.closed _)
    intro x cx
    rw [someArg m h (sectionClosed cf _)]
    constructor
    · rintro ⟨y,cy,k⟩ v
      rw [sectionAt f cy, u _ (packClosed cx cy)] at k
      exact k (v y cy)
    · intro miss
      apply Classical.byContradiction
      intro none
      apply miss
      intro y cy
      exact Classical.byContradiction fun k =>
        none ⟨y,cy,by rw [sectionAt f cy, u _ (packClosed cx cy)]; exact k⟩

theorem query (t : Ty) : two J (L (answer rules L) t) := by
  have u : Tags.Fin (cell t) :=
    ExactStep.finite (constFin _) (constFin _) finId (constFin _)
  have c (x) (hx : Closed x) : Closed (cell t x) := closedRec _ (cp _) hx cb
  constructor
  · apply build (yesFin E u) (fun _ _ => closedAp h.closed _)
    exact fun x hx => (positive h (c x hx)).trans (lookup rules m t x)
  · apply build (noFin E u) (fun _ _ => closedAp h.closed _)
    exact fun x hx => (negative m h (c x hx)).trans (not_congr (lookup rules m t x))
end

def combine (l r : Table) (a : Can) : Ty → D → Prop
  | .arr _ t => l a t
  | .all t => r a t
  | .var _ => fun _ => False

/-- Use disjoint type codes for two arbitrary libraries of atoms. -/
theorem compileFormula {P} (p : Formula P) :
    ∃ B : Table, increasing B ∧ ∀ (L : Table), increasing L →
      (∀ t, ∃ u, ∀ a, L a u = B a t) →
      ∀ {J E}, Reflect (answer rules L) J E → two J (P (answer rules L)) := by
  induction p with
  | @atom P g =>
    refine ⟨fun a _ => P a,fun {_ _} s _ => g s,fun L l covers _ _ h => ?_⟩
    obtain ⟨u,d⟩ := covers (.var 0)
    exact (query l h u).congr fun x _ => iff_of_eq (congrFun (d _) x)
  | imp _ _ ih ij =>
    obtain ⟨b,m,f⟩ := ih
    obtain ⟨c,n,g⟩ := ij
    refine ⟨combine b c,?_,fun L l covers _ _ h =>
      implication l h (f L l (fun t => covers (.arr (.var 0) t)) h)
        (g L l (fun t => covers (.all t)) h)⟩
    intro a d s t x k
    cases t with
    | var => exact k
    | arr _ t => exact m s t x k
    | all t => exact n s t x k
  | all _ ih =>
    obtain ⟨b,m,f⟩ := ih
    exact ⟨b,m,fun L l covers _ _ h => quantify l h (f L l covers h)⟩
  | equiv _ e ih =>
    obtain ⟨b,m,f⟩ := ih
    exact ⟨b,m,fun L l covers _ _ h => (f L l covers h).congr (e _)⟩

theorem notFirstOrder {k n e d} (s : Embeds k (body n) n e d) :
    ¬ Formula (fun a => test a n) := by
  intro p
  obtain ⟨L,m,f⟩ := compileFormula p
  obtain ⟨_,c,u⟩ := (f L m (fun t => ⟨t,fun _ => rfl⟩) (reflects s (answer rules L))).2
  exact diagonal c u

end F17.RigidAnswer
