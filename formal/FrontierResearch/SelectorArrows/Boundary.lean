import FrontierResearch.SelectorArrows.Admission

/-! The predicate at I changes when an endomorphism tag is selected.
A counterexample to copying the old predicate, on a closed value. -/
namespace F17.SelectorArrows.Boundary
open Pure.Model Diagonal ProperSubtree
open Tags (ap absD constFin closedAbs eval bot cb tiny cp initial)
open Tags.Boundary (finId)

def endo (i) := Tree.arr i i
def ident := absD (fun x => x)

theorem identPasses (i W) : holds W (ty (endo i)) initial ident := by
  intro x c m
  rw [ident,eval finId c]
  exact m

theorem nonzero : ¬ tiny.holds ident := by
  intro p
  change ident = bot at p
  have v : ident (.arr [.ground] .ground) := member (show Tok.ground ∈ [Tok.ground] by simp)
  rw [p] at v
  exact v

def pulse (i) := absD (fun t a => t (key (ty (endo i))) ∧ absD (fun _ => ident) a)

theorem continuous (i) :
    Tags.Fin (fun t a => t (key (ty (endo i))) ∧ absD (fun _ => ident) a) :=
  fun t a => both (finId t _) (constFin _ t a)

theorem closedPulse (i) : Closed (pulse i) := by
  have c : Closed ident := closedAbs finId (fun _ p => p)
  have k := closedAbs (constFin ident) (fun _ _ => c)
  exact closedAbs (continuous i) (fun _ _ _ _ e h => ⟨h.1,k e h.2⟩)

theorem onPulse (i) {x} (p : Closed x) :
    ap (ap (pulse i) (code (ty (endo i)))) x = ident := by
  have e : ap (pulse i) (code (ty (endo i))) = absD (fun _ => ident) := by
    rw [pulse,eval (continuous i) (show Closed (code (ty (endo i))) from cp _)]
    funext a
    simp
  rw [e,eval (constFin _) p]

theorem offPulse {t i} (d : t ≠ ty (endo i)) (x) : ap (ap (pulse i) (code t)) x = bot := by
  have e : ap (pulse i) (code t) = bot := by
    rw [pulse,eval (continuous i) (show Closed (code t) from cp _)]
    funext a
    simp [d,bot]
  rw [e,Tags.apBot]

theorem test (W i) : holds W I initial (pulse i) ↔ ∀ q, W (ty (endo i)) q → q.holds ident := by
  constructor
  · intro h q m
    rw [← onPulse i cb]
    exact h _ (shape _).1 q m bot cb q.base
  intro h t _ q u x c _
  by_cases d : t = ty (endo i)
  · subst t
    rw [onPulse _ c]
    exact h q u
  rw [offPulse d]
  exact q.base

theorem cross (i J K) :
    ((Q J (.atom 1)).holds (pulse i) ↔ endo i ∈ J) ∧
    ¬ (FiniteSelectors.Q K 1).holds (pulse i) := by
  have w : FiniteSelectors.free K (ty (endo i)) := by intro j _ e; cases e
  rw [original,FiniteSelectors.original]
  change (holds _ I _ _ ↔ _) ∧ ¬ holds _ I _ _
  rw [test,test]
  constructor
  · constructor
    · intro h
      exact Classical.byContradiction (fun d => nonzero (h _ (absent d tiny)))
    intro m q v
    exact (v _ m rfl _).mpr ((original _ _ _).mpr (identPasses _ _))
  intro h
  exact nonzero (h _ (FiniteSelectors.outside w tiny))

/-- If I is still frozen at a selector-only solution, the literal I
can fail even when every other selected coordinate is updated. -/
def stale (J : List Tree) (K : List Nat) : Policy := fun t q =>
  (t = I → ∀ x, q.holds x ↔ (FiniteSelectors.Q K 1).holds x) ∧
  (t ≠ I → policy J t q)

theorem staleFailure {J i} (m : endo i ∈ J) (K) : ¬ accepts (stale J K) (stale J K) := by
  let v : Assign := fun _ => ty (endo i)
  let a : Tags.Assignment := fun _ => Q J (endo i)
  have o : legal v := fun _ => (shape _).1
  have u : agrees (stale J K) v a := fun _ =>
    ⟨fun e => (by cases e),fun _ => own _ _⟩
  have p : holds (stale J K) I initial (pulse i) := by
    apply (test _ _).mpr
    intro q h
    exact (h.2 (by intro e; cases e) _ m rfl _).mpr ((original _ _ _).mpr (identPasses _ _))
  intro h
  have y := (h o u I).1 rfl (pulse i)
  rw [← fixed (show Ty.ok 0 I from (shape (.atom 1)).1) (stale J K) a initial] at p
  exact (cross i J K).2 (y.mp p)

end F17.SelectorArrows.Boundary
