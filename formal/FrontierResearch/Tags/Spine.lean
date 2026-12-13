import FrontierResearch.Tags.Typing

namespace F17.Tags
open Pure.Model

/-- true means every universal is positive, false means every one is negative. -/
def uniform : Bool → Ty → Prop
  | _, .var _ => True
  | p, .arr a b => uniform (!p) a ∧ uniform p b
  | p, .all b => p = true ∧ uniform p b

def eligible : Ty → Prop
  | .var _ => True
  | .arr a b => uniform true a ∧ eligible b
  | .all b => eligible b

def count : Ty → Nat
  | .var _ => 0
  | .arr _ b => count b
  | .all b => count b + 1

@[simp] theorem countLift (t : Ty) (k) : count (t.liftAt k) = count t := by
  induction t generalizing k <;> simp_all [Ty.liftAt, count]

def allTags : World := fun _ => True

/-- Positive predicates shrink as the set of tags grows.
    Negative predicates grow. -/
theorem variance (z W t σ f) :
    (uniform true t → holds z allTags t σ f → holds z W t σ f) ∧
    (uniform false t → holds z W t σ f → holds z allTags t σ f) := by
  induction t generalizing σ f with
  | var i => exact ⟨fun _ h => h, fun _ h => h⟩
  | arr a b ha hb =>
    constructor
    · intro p h x hx k
      exact (hb _ _).1 p.2 (h x hx ((ha _ _).2 p.1 k))
    · intro p h x hx k
      exact (hb _ _).2 p.2 (h x hx ((ha _ _).1 p.1 k))
  | all b hb =>
    constructor
    · intro p h i _ c
      exact (hb _ _).1 p.2 (h i trivial c)
    · intro p; cases p.1

/-- A failed test on an eligible carrier uses at most count t tags.
    The set of tags can be chosen after seeing the failed test. -/
theorem support {z t σ f} (p : eligible t) (h : ¬ holds z allTags t σ f) :
    ∃ us : List Nat, us.length ≤ count t ∧
      ∀ W : World, (∀ i ∈ us, W i) → ¬ holds z W t σ f := by
  induction t generalizing σ f with
  | var i => exact ⟨[],Nat.le_refl 0,fun _ _ => h⟩
  | arr a b _ hb =>
    by_cases k : ∃ x, Closed x ∧ holds z allTags a σ x ∧ ¬ holds z allTags b σ (ap f x)
    · obtain ⟨x,hx,q,e⟩ := k
      obtain ⟨us,m,l⟩ := hb p.2 e
      exact ⟨us,m,fun W w y => l W w (y x hx ((variance z W a σ x).1 p.1 q))⟩
    · exact False.elim (h (fun x hx q => Classical.byContradiction
        (fun e => k ⟨x,hx,q,e⟩)))
  | all b hb =>
    by_cases k : ∃ i c, ¬ holds z allTags b (extendAt 0 c σ) (ap f (z.get i))
    · obtain ⟨i,c,e⟩ := k
      obtain ⟨us,m,l⟩ := hb p e
      exact ⟨i :: us, Nat.succ_le_succ m, fun W w y =>
        l W (fun _ v => w _ (List.mem_cons_of_mem _ v)) (y i (w i (by simp)) c)⟩
    · exact False.elim (h (fun i _ c => Classical.byContradiction
        (fun e => k ⟨i,c,e⟩)))

end F17.Tags
