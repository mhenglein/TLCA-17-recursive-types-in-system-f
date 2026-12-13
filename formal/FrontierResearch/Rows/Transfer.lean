import FrontierResearch.Rows.Gather

namespace F17.Rows
open Finite (words)

theorem liftQuery {W k i σ z} {d : List Path} (a : Alphabet W k) (u : k.Nodup) (m : d.length < k.length)
    (g : ∀ q, W i q ↔ options (words k (most d + 1)) q)
    (p : holds (small W i (words k (most d + 1))) (query d) σ z) :
    holds W (query d) σ z := by
  let l := words k (most d + 1)
  rw [queryTest] at p ⊢
  intro t o q v f b x e y
  have sub : Included (small W i l) W := fun _ _ h => h.1
  by_cases h : t = i
  · subst t
    rcases (g _).mp v with rfl|r
    · obtain ⟨j,hj,r⟩ := spare a u m b
      have b' : reduced l (omitOne j) := .inr ⟨j,hj,rfl⟩
      exact (p i o _ ⟨(g _).mpr (.inr b'),fun _ => b'⟩ f
        (restrict sub r) x e y).1
    exact p i o q ⟨v,fun _ => r⟩ f (restrict sub b) x e y
  exact p t o q ⟨v,fun e => False.elim (h e)⟩ f (restrict sub b) x e y

theorem transfer {W k σ y} {d : List Path} {is : List Ty} (a : Alphabet W k) (u : k.Nodup)
    (m : d.length < k.length) (g : ∀ i ∈ is, ∀ q, W i q ↔ options (words k (most d + 1)) q)
    (two : ∀ t, ∃ i ∈ is, t ≠ i)
    (p : ∀ i ∈ is, holds (small W i (words k (most d + 1))) (N d) σ y) :
    holds W (N d) σ y := by
  intro t o q v f c b
  obtain ⟨i,h,e⟩ := two t
  apply p i h t o q ⟨v,fun s => False.elim (e s)⟩ f c
  intro x hx s r z hz w
  exact b x hx s r.1 z hz (liftQuery a u m (g i h) w)

end F17.Rows
