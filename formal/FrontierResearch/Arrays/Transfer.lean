import FrontierResearch.Arrays.List

namespace F17.Arrays

def reduced (d : Nat) (q : Can) := q = top ∨ ∃ b, Rate d b ∧ q = band b
def options (d : Nat) (q : Can) := q = full ∨ reduced d q
def small (d : Nat) (W : Policy) (i : Ty) : Policy := fun t q =>
  W t q ∧ (t = fixed i → reduced d q)

theorem sub {W k} (a : Alphabet W k) (d i) : Alphabet (small d W i) k :=
  ⟨a.valid,fun t h => ⟨a.total t h,fun _ => .inl rfl⟩,fun _ _ h => a.only _ _ h.1,a.length⟩

theorem liftQuery {W k i σ n l z} (a : Alphabet W k) (g : ∀ q, W (fixed i) q ↔ options (most l) q)
    (p : holds (small (most l) W i) (query l) σ n z) : holds W (query l) σ n z := by
  intro m e t o q v
  rw [manyTest]
  intro r u fs h x c b
  let U := small (most l) W i
  have keep (q) (v : U t q) (w : All U q r l fs) :
      q.holds r (act (give (act z (markTag t)) fs) x) :=
    (manyTest _ _ _ _ _).mp (p m e t o q v) r u fs w x c b
  have unchanged := fewer (U := U) (W := W) (fun _ _ v => v.1) h
  by_cases id : t = fixed i
  · subst t
    rcases (g q).mp v with rfl|s
    · obtain ⟨d,y,w⟩ := common a (sub a (most l) i) h
      have v : reduced (most l) (band d) := .inr ⟨_,y,rfl⟩
      exact (keep _ ⟨(g _).mpr (.inr v),fun _ => v⟩ (w d (fun _ _ a => a))).1
    exact keep q ⟨v,fun _ => s⟩ unchanged
  exact keep q ⟨v,fun e => False.elim (id e)⟩ unchanged

theorem transfer {W k σ n l y} {is : List Ty} (a : Alphabet W k)
    (g : ∀ i ∈ is, ∀ q, W (fixed i) q ↔ options (most l) q)
    (two : ∀ t, ∃ i ∈ is, t ≠ i)
    (p : ∀ i ∈ is, holds (small (most l) W i) (N l) σ n y) :
    holds W (N l) σ n y := by
  intro m b t o q v r e f c u
  obtain ⟨i,h,d⟩ := two (t 0)
  apply p i h m b t o q ⟨v,fun s => False.elim (d (congrFun s 0))⟩ r e f c
  intro k l x hx s w j le z hz pz
  exact u k l x hx s w.1 j le z hz (liftQuery a (g i h) pz)

end F17.Arrays
