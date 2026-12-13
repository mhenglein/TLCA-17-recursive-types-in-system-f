import FrontierResearch.ProperSubtree.Law

/-! A simultaneous greatest fixed point supplies lower bounds at a list
of tags. Enlarging the bounds removes tests. Only the quantified nodes
of a component need to be positive for this monotonicity argument. -/
namespace F17.ProperSubtree
open Pure.Model Diagonal
open Tags (Can tiny initial)

def positive (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => positive (!p) a ∧ positive p b
  | .all b => p = true ∧ positive p b

theorem restrict {W V : Policy} (sub : ∀ i q, V i q → W i q) (t σ x) :
    (positive true t → holds W t σ x → holds V t σ x) ∧
    (positive false t → holds V t σ x → holds W t σ x) := by
  induction t generalizing σ x with
  | var => exact ⟨fun _ h => h,fun _ h => h⟩
  | arr a b l r =>
    constructor
    · intro k f y h m
      exact (r _ _).1 k.2 (f y h ((l _ _).2 k.1 m))
    · intro k f y h m
      exact (r _ _).2 k.2 (f y h ((l _ _).1 k.1 m))
  | all b ih =>
    constructor
    · intro k f i o q h
      exact (ih _ _).1 k.2 (f i o q (sub i q h))
    · intro k; cases k.1

abbrev Family := Ty → Can

def lower (L : List Ty) (Q : Family) : Policy :=
  fun t q => t ∈ L → ∀ x, (Q t).holds x → q.holds x

def next (L : List Ty) (Q : Family) : Family :=
  fun t => interp (lower L Q) t initial

def leOn (L : List Ty) (Q R : Family) :=
  ∀ t ∈ L, ∀ x, (Q t).holds x → (R t).holds x

theorem monotone {L : List Ty} (pos : ∀ t ∈ L, positive true t)
    {Q R} (h : leOn L Q R) : leOn L (next L Q) (next L R) := by
  have sub : ∀ i q, lower L R i q → lower L Q i q :=
    fun i _ a u x b => a u x (h i u x b)
  exact fun t v x => (restrict sub t initial x).1 (pos t v)

def greatest (L : List Ty) : Family := fun t =>
  ⟨fun x => ∃ Q, leOn L Q (next L Q) ∧ (Q t).holds x,
    ⟨fun _ => tiny,fun i _ x h => by
      change x = Tags.bot at h
      subst x
      exact (next L (fun _ => tiny) i).base, rfl⟩⟩

/-- Both inclusions are essential. The first types literal instances.
The second justifies a positive hole carrying an arbitrary allowed predicate. -/
theorem equilibrium {L : List Ty} (pos : ∀ t ∈ L, positive true t) :
    leOn L (greatest L) (next L (greatest L)) ∧
    leOn L (next L (greatest L)) (greatest L) := by
  have post : leOn L (greatest L) (next L (greatest L)) := by
    rintro t v x ⟨Q,a,h⟩
    have b : leOn L Q (greatest L) := fun _ _ _ y => ⟨Q,a,y⟩
    exact monotone pos b t v x (a t v x h)
  exact ⟨post,fun _ _ _ y => ⟨_,monotone pos post,y⟩⟩

def baseline (L : List Ty) := lower L (greatest L)

theorem free {L t} (y : t ∉ L) (q) : baseline L t q :=
  fun e => False.elim (y e)

theorem spare (L : List Ty) : ∃ t, Ty.ok 0 t ∧ t ∉ L := by
  let xs := Probes.supply 0 L.length
  have b : ¬ xs ⊆ L := by
    intro e
    have h := (Probes.distinct _ _).length_le_of_subset e
    rw [Probes.size] at h
    exact Nat.not_succ_le_self _ h
  apply Classical.byContradiction
  intro none
  exact b (fun {i} m => Classical.byContradiction
    (fun h => none ⟨i,(Probes.fresh m).1,h⟩))

end F17.ProperSubtree
