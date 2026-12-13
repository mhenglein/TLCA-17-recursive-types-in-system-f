import FrontierResearch.Growth.List

namespace F17.Growth
open Diagonal (code)

def reduced (q : Can) := q = top ∨ ∃ b, q = band b
def options (q : Can) := q = full ∨ reduced q
def small (W : Policy) (i : Ty) : Policy := fun t q =>
  W t q ∧ (t = i → reduced q)

theorem liftQuery {W i σ n l z} (g : ∀ q, W i q ↔ options q)
    (p : holds (small W i) (query l) σ n z) : holds W (query l) σ n z := by
  intro m e t o q v
  rw [manyTest]
  intro r a fs u x c b
  have keep (q) (v : small W i t q) (w : All q r l fs) :
      q.holds r (act (give (act z (diag (code t))) fs) x) :=
    (manyTest _ _ _ _ _).mp (p m e t o q v) r a fs w x c b
  by_cases h : t = i
  · subst t
    rcases (g q).mp v with rfl|s
    · obtain ⟨d,k⟩ := common u
      have e' : reduced (band d) := .inr ⟨_,rfl⟩
      exact includes (keep _ ⟨(g _).mpr (.inr e'),fun _ => e'⟩ (k _ (Nat.le_refl d)))
    exact keep q ⟨v,fun _ => s⟩ u
  exact keep q ⟨v,fun e => False.elim (h e)⟩ u

theorem transfer {W σ n l y} {is : List Ty}
    (g : ∀ i ∈ is, ∀ q, W i q ↔ options q)
    (two : ∀ t, ∃ i ∈ is, t ≠ i)
    (p : ∀ i ∈ is, holds (small W i) (N l) σ n y) :
    holds W (N l) σ n y := by
  intro m a t o q v r b f c u
  obtain ⟨i,h,e⟩ := two t
  apply p i h m a t o q ⟨v,fun s => False.elim (e s)⟩ r b f c
  intro k d x hx s w j le z hz pz
  exact u k d x hx s w.1 j le z hz (liftQuery (g i h) pz)

end F17.Growth
