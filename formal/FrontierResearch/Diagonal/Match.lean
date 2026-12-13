import FrontierResearch.Diagonal.Code

namespace F17.Diagonal
open Pure.Model
open Tags (Family Fin cb cp)

theorem larger {t : Ty} (u : t.ok 0) (d : Nat) : t.ok d := by
  induction d with
  | zero => exact u
  | succ _ ih => exact Stream.larger ih

theorem filledClosed {τ} (h : ∀ i, (τ i : Ty).ok 0) (a d) : (fill τ a d).ok d := by
  induction a generalizing d with
  | var i =>
    rw [fill]; split
    · assumption
    · exact larger (h _) d
  | arr a b p q => exact ⟨p _,q _⟩
  | all b p => exact p _

theorem literal {a : Ty} {d} (o : a.ok d) (τ) : fill τ a d = a := by
  induction a generalizing d with
  | var i => exact if_pos o
  | arr a b p q => rw [fill,p o.1,q o.2]
  | all b p => rw [fill,p o]

theorem okRead (a d ξ t) (h : reads a d ξ t) : Ty.ok d t := by
  induction a generalizing d t with
  | var i =>
    simp only [reads] at h
    split at h
    · subst t; assumption
    · exact larger h.1 d
  | arr a b p q =>
    cases t <;> try contradiction
    exact ⟨p _ _ h.1,q _ _ h.2⟩
  | all b p => cases t <;> first | contradiction | exact p (d+1) _ h

theorem lookup (a ξ t) (u : Ty.ok 0 t) : tag a ξ (key t) ↔ reads a 0 ξ t := by
  cases a with
  | var i => simp [reads,tag,u]
  | _ =>
    constructor
    · rintro ⟨s,h,e⟩
      rwa [← apart _ _ (.inl e)]
    · exact fun h => ⟨t,h,.refl⟩

theorem closedTag (a : Ty) {ξ} (g : Valid ξ) : Closed (tag a ξ) := by
  cases a with
  | var i => exact g i
  | _ => exact fun _ _ e ⟨t,h,f⟩ => ⟨t,h,f.trans e⟩

theorem finRead (a : Ty) {g} (h : Family g) (x d t) :
    FiniteAt x (fun y => reads a d (g y) t) := by
  induction a generalizing d t with
  | var i =>
    by_cases u : i < d
    · simp only [reads,u,↓reduceIte]; exact fun k => ⟨[],by simp [Fits],fun _ _ => k⟩
    · simp only [reads,u,↓reduceIte]
      exact both (fun k => ⟨[],by simp [Fits],fun _ _ => k⟩) (h _ x _)
  | arr a b p q => cases t <;> first | exact both (p _ _) (q _ _) | intro k; contradiction
  | all b p => cases t <;> first | exact p _ _ | intro k; contradiction

theorem finTag (a : Ty) {g} (h : Family g) : Tags.Fin (fun y => tag a (g y)) := by
  cases a with
  | var i => exact h i
  | _ =>
    rintro x z ⟨t,m,e⟩
    obtain ⟨us,u,f⟩ := finRead _ h x _ t m
    exact ⟨us,u,fun y v => ⟨t,f y v,e⟩⟩

end F17.Diagonal
