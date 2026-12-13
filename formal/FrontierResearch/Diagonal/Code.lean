import FrontierResearch.Interaction.Control

/-! Each closed type has a private finite observation. A test at depth d
matches bound indices literally and reads only closed trees from a tag. -/
namespace F17.Diagonal
open Pure.Model
open Tags (token point cp)

def pair (a b : Tok) := Tok.arr [a] b

theorem parts {a b c d} (h : Ent (pair a b) (pair c d)) : Ent c a ∧ Ent b d := by
  obtain ⟨t,u,w⟩ := (view h).1 a (by simp [dom,pair])
  simp [pair,dom] at u
  exact ⟨u ▸ w,(view h).2⟩

def key : Ty → Tok
  | .var i => pair (token 0) (token i)
  | .arr a b => pair (token 1) (pair (key a) (key b))
  | .all b => pair (token 2) (key b)

theorem apart (s t : Ty) (h : Ent (key s) (key t) ∨ Ent (key t) (key s)) : s = t := by
  induction s generalizing t with
  | var i =>
    cases t <;> rcases h with h|h <;> try exact False.elim (by have e := Tags.unique (parts h).1; contradiction)
    · exact congrArg Ty.var (Tags.unique (parts h).2)
    · exact congrArg Ty.var (Tags.unique (parts h).2).symm
  | arr a b p q =>
    cases t <;> rcases h with h|h <;> try exact False.elim (by have e := Tags.unique (parts h).1; contradiction)
    · rw [p _ (.inr (parts (parts h).2).1),q _ (.inl (parts (parts h).2).2)]
    · rw [p _ (.inl (parts (parts h).2).1),q _ (.inr (parts (parts h).2).2)]
  | all b p =>
    cases t <;> rcases h with h|h <;> try exact False.elim (by have e := Tags.unique (parts h).1; contradiction)
    · exact congrArg Ty.all (p _ (.inl (parts h).2))
    · exact congrArg Ty.all (p _ (.inr (parts h).2))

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

def fill (τ : Nat → Ty) : Ty → Nat → Ty
  | .var i, d => if i < d then .var i else τ (i-d)
  | .arr a b, d => .arr (fill τ a d) (fill τ b d)
  | .all b, d => .all (fill τ b (d+1))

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

end F17.Diagonal
