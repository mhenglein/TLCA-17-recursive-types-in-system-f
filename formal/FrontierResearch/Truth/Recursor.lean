import FrontierResearch.Mendler
import FrontierResearch.Tuples.Inputs

namespace F17.Truth

abbrev Assignment := Nat → Prop

def extendAt (k : Nat) (c : Prop) (σ : Assignment) : Assignment := fun i =>
  if i < k then σ i else if i = k then c else σ (i-1)

theorem next (k c q σ) : extendAt (k+1) c (extendAt 0 q σ) = extendAt 0 q (extendAt k c σ) := by
  funext i; cases i with
  | zero => rfl
  | succ i =>
    simp [extendAt]
    split
    · rfl
    · split
      · rfl
      · cases i with
        | zero => omega
        | succ => simp


def means : Ty → Assignment → Prop
  | .var i, σ => σ i
  | .arr a b, σ => means a σ → means b σ
  | .all b, σ => ∀ c : Prop, means b (extendAt 0 c σ)

theorem weaken (t k c σ) :
    means (Ty.liftAt k t) (extendAt k c σ) = means t σ := by
  induction t generalizing k σ with
  | var i =>
    simp only [Ty.liftAt,means,extendAt]
    split
    · simp_all
    · split <;> first | rfl | omega | (split <;> first | rfl | omega)
  | arr a b ha hb => simp only [Ty.liftAt,means,ha,hb]
  | all b hb => simp only [Ty.liftAt,means,← next,hb]

theorem substitute (t k u σ) :
    means (Ty.put k u t) σ = means t (extendAt k (means u σ) σ) := by
  induction t generalizing k σ u with
  | var i =>
    by_cases h : i < k
    · simp [Ty.put,means,extendAt,h]
    · by_cases e : i = k
      · subst i; simp [Ty.put,means,extendAt]
      · simp [Ty.put,means,extendAt,h,e]
  | arr a b ha hb => simp only [Ty.put,means,ha,hb]
  | all b hb => simp only [Ty.put,means,hb,weaken,next]

def satisfies (σ : Assignment) (Γ : List Ty) :=
  ∀ (i : Nat) a, Γ[i]? = some a → means a σ

theorem typing {n Γ m t} (h : Has n Γ m t) {σ} (g : satisfies σ Γ) : means t σ := by
  induction h generalizing σ with
  | var h => exact g _ _ h
  | app _ _ hf hx => exact hf g (hx g)
  | lam _ _ ih =>
    intro a
    apply ih
    intro i b e
    cases i with
    | zero => simp at e; subst b; exact a
    | succ j => exact g j b e
  | inst _ _ ih => rw [substitute]; exact ih g _
  | gen _ ih =>
    intro c
    apply ih
    intro j a hj
    rw [List.getElem?_map] at hj
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hj
    rw [weaken]; exact g j b hb

theorem poly (t σ) : means (P t) σ ↔ means t σ := by
  constructor
  · intro h
    have r := h True trivial
    rw [weaken] at r; exact r
  · intro h c _
    rw [weaken]; exact h

theorem step (t y σ) : means (RAlg t y) σ := by
  intro x _ r p
  exact r ((poly _ _).mp p)

theorem impossible {n t r} (hr : Has n [] r (RType t)) (σ) : ¬ means t σ := by
  have h := typing hr (σ := σ) (by intro i a e; simp at e)
  have e := h False (step _ _ _)
  intro p; apply e; rw [weaken]; exact p

theorem uninhabited {n t r m a} (hr : Has n [] r (RType t)) (h : Has m [] a t) : False :=
  impossible hr (fun _ => True) (typing h (by intro i b e; simp at e))

def functionBox := Ty.all (.arr (.arr (P (.arr (.var 0) (.var 0))) (.var 0)) (.var 0))

theorem functionTrue (σ) : means functionBox σ := by
  intro a k
  apply k
  exact (poly _ _).mpr (fun x => x)

theorem iter (n σ) : means (Words.series n) σ → σ 0 := by
  induction n with
  | zero => exact id
  | succ n ih => intro h; exact ih ((poly _ _).mp h)

theorem wordsFalse (n σ) : ¬ means (Words.carrier n) σ := by
  intro h
  exact h False (iter n (extendAt 0 False σ))

end F17.Truth
