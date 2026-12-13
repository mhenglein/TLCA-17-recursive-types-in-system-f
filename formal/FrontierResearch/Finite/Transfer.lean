import FrontierResearch.Finite.Count

namespace F17.Finite
open Pure.Model Diagonal
open Tags (Can extendAt ap)
open Joins (palette omitOne small options reduced)

theorem queryTest (W d σ z) : holds W (query d) σ z ↔
    ∀ t : Ty, t.ok 0 → ∀ q, W t q → ∀ f, Closed f → accepts W q d f →
    ∀ x, Closed x → (σ 0).holds x → q.holds (ap (ap (ap z (code t)) f) x) := by
  constructor
  · intro h t o q v f c b
    exact h t o q v f c ((test W d 0 (extendAt 0 q σ) f).mpr b)
  · intro h t o q v f c b
    exact h t o q v f c ((test W d 0 (extendAt 0 q σ) f).mp b)

theorem liftQuery {W k i d σ z} (a : Alphabet W k) (u : k.Nodup) (m : k.length = 4)
    (g : ∀ q, W i q ↔ options (words k (d+1)) q)
    (p : holds (small W i (words k (d+1))) (query d) σ z) :
    holds W (query d) σ z := by
  let l := words k (d+1)
  rw [queryTest] at p ⊢
  intro t o q v f c b x e y
  have sub : ∀ t p, small W i l t p → W t p := fun _ _ h => h.1
  by_cases h : t = i
  · subst t
    rcases (g _).mp v with rfl|r
    · obtain ⟨j,hj,r⟩ := spare a u m b
      have b' : reduced l (omitOne j) := .inr ⟨j,hj,rfl⟩
      exact Joins.subset j _ (p i o _ ⟨(g _).mpr (.inr b'),fun _ => b'⟩ f c
        (fewer sub r) x e y)
    exact p i o q ⟨v,fun _ => r⟩ f c (fewer sub b) x e y
  exact p t o q ⟨v,fun e => False.elim (h e)⟩ f c (fewer sub b) x e y

theorem transfer {W k d σ y} {is : List Ty} (a : Alphabet W k) (u : k.Nodup)
    (m : k.length = 4) (g : ∀ i ∈ is, ∀ q, W i q ↔ options (words k (d+1)) q)
    (two : ∀ t, ∃ i ∈ is, t ≠ i)
    (p : ∀ i ∈ is, holds (small W i (words k (d+1))) (N d) σ y) :
    holds W (N d) σ y := by
  intro t o q v f c b
  obtain ⟨i,h,e⟩ := two t
  apply p i h t o q ⟨v,fun s => False.elim (e s)⟩ f c
  intro x hx s r z hz w
  exact b x hx s r.1 z hz (liftQuery a u m (g i h) w)

end F17.Finite
