import FrontierResearch.ExactResources.Conversion

/-! The menu at the empty type argument admits every predicate.
Nonempty arguments can have their own policies. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


abbrev Pred (A : Type) := A → Prop
abbrev Assignment (w : Web) := Nat → Pred w.D

def supports (x : Value A R) (P : Pred A) := ∀ a r, x a r → P a
def present (x : Value A R) : Pred A := fun a => ∃ r, x a r
def offer (R : Type) [Cost R] (P : Pred A) : Value A R := fun a r => P a ∧ r = 0
def fits (P : Pred A) (l : Bag A) := supply (offer Trivial P) l 0
def nothing (A : Type) : Pred A := fun _ => False

theorem fitsAt (P : Pred A) (l : List A) :
    fits P (bag l) ↔ ∀ a ∈ l, P a := by
  induction l with
  | nil => simp [fits,show bag ([] : List A) = 0 from rfl]
  | cons a l h =>
    rw [← consB]
    unfold fits at h ⊢
    rw [addSupply]
    constructor
    · rintro ⟨u,v,p,q,_⟩
      have y := (oneSupply _ _ _).mp p
      exact List.forall_mem_cons.mpr ⟨y.1,h.mp q⟩
    intro k
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp k
    exact ⟨0,0,(oneSupply _ _ _).mpr ⟨p,rfl⟩,h.mpr q,rfl⟩

theorem fitsOne (P : Pred A) (a) : fits P (single a) ↔ P a := by simp [single,fitsAt]
theorem fitsEmpty (P : Pred A) : fits P 0 := rfl

theorem provides {x : Value A R} {P l r} (s : supports x P) (h : supply x l r) :
    fits P l := by
  obtain ⟨l,rfl⟩ := listRep l
  rw [fitsAt]
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨u,v,p,q,_⟩ := (show gather x (a::l) r from h)
    exact List.forall_mem_cons.mpr ⟨s _ _ p,ih q⟩

theorem provided {P : Pred A} {l} (h : fits P l) (R : Type) [Cost R] :
    supply (offer R P) l 0 := by
  obtain ⟨l,rfl⟩ := listRep l
  rw [fitsAt] at h
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp h
    exact (show gather _ _ _ from ⟨0,0,⟨p,rfl⟩,ih q,addZero _⟩)

variable {w : Web}

structure Policy (w : Web) where
  permits : Pred w.L → Pred w.D → Prop
  all : ∀ P, permits (nothing w.L) P

def interp (m : Policy w) : Ty → Assignment w → Pred w.D
  | .var i, σ => σ i
  | .arr a b, σ => fun p =>
      fits (interp m a σ) (w.tm.arg p) → interp m b σ (w.tm.result p)
  | .all b, σ => fun p => ∀ L P, m.permits L P → fits L (w.ty.arg p) →
      interp m b (front P σ) (w.ty.result p)

theorem weak (m : Policy w) (t k P σ) :
    interp m (Ty.liftAt k t) (add k P σ) = interp m t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,interp,add]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b f g => simp only [Ty.liftAt,interp,f,g]
  | all b h => simp only [Ty.liftAt,interp,← next,h]

theorem substTy (m : Policy w) (t k u σ) :
    interp m (Ty.put k u t) σ = interp m t (add k (interp m u σ) σ) := by
  induction t generalizing k u σ with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,interp,add,h]
    by_cases e : i = k
    · subst i; simp [Ty.put,interp,add]
    simp [Ty.put,interp,add,h,e]
  | arr a b f g => simp only [Ty.put,interp,f,g]
  | all b h => simp only [Ty.put,interp,h,front,weak,← next]

end F17.ExactResources
