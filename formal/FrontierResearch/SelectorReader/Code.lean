import FrontierResearch.SelectorArrows.Law

/-! An antichain of tags with a common supply of challenges.
The variable and binder clauses follow Diagonal.Code and Match. -/
namespace F17.SelectorReader
open Pure.Model
open Tags (point cp Family)
open Diagonal (fill larger filledClosed literal)

def challenge (t) := Tok.arr [.ground] (Diagonal.key t)
def key (t) := Tok.arr [challenge t] .ground

theorem apart (s t : Ty) (h : Ent (key s) (key t) ∨ Ent (key t) (key s)) : s = t := by
  rcases h with h|h
  · exact Diagonal.apart _ _ (.inr (Diagonal.parts (Diagonal.parts h).1).2)
  · exact Diagonal.apart _ _ (.inl (Diagonal.parts (Diagonal.parts h).1).2)

def code (t : Ty) := point (key t)

@[simp] theorem hit (s t : Ty) : code s (key t) ↔ s = t :=
  ⟨fun h => apart _ _ (.inl h),by rintro rfl; exact .refl⟩

def reads : Ty → Nat → Env → Ty → Prop
  | .var i, d, ξ, t =>
      if i < d then t = .var i else t.ok 0 ∧ ξ (i-d) (key t)
  | .arr a b, d, ξ, .arr s t => reads a d ξ s ∧ reads b d ξ t
  | .all b, d, ξ, .all t => reads b (d+1) ξ t
  | _, _, _, _ => False

def bundle (a : Ty) (ξ : Env) : D :=
  fun v => ∃ t, reads a 0 ξ t ∧ Ent (key t) v

def tag (a : Ty) (ξ : Env) : D :=
  match a with
  | .var i => ξ i
  | _ => bundle a ξ

def coded (τ : Nat → Ty) : Env := fun i => code (τ i)

theorem filled {τ} (h : ∀ i, (τ i : Ty).ok 0) (a d t) :
    reads a d (coded τ) t ↔ t = fill τ a d := by
  induction a generalizing d t with
  | var i =>
    by_cases v : i < d
    · simp [reads,fill,v]
    · simp only [reads,fill,v,↓reduceIte,coded,hit]
      exact ⟨fun p => p.2.symm,by rintro rfl; exact ⟨h _,rfl⟩⟩
  | arr a b p q => cases t <;> simp [reads,fill,p,q]
  | all b p => cases t <;> simp [reads,fill,p]

theorem packed {τ} (h : ∀ i, (τ i : Ty).ok 0) (a) :
    tag a (coded τ) = code (fill τ a 0) := by
  cases a with
  | var i => simp [tag,coded,fill]
  | _ => funext x; simp [tag,bundle,filled h,code,point]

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

end F17.SelectorReader
