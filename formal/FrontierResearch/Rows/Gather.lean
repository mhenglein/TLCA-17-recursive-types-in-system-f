import FrontierResearch.Rows.Count

/-! Keep every actual input while deleting one row. -/
namespace F17.Rows
open Pure.Model
open Diagonal (code)
open Finite (words size nodup)

def All (W : Policy) (q : Can) : List Path → List Row → Prop
  | [], [] => True
  | p :: l, f :: fs => good f ∧ accepts W q p f ∧ All W q l fs
  | _, _ => False

def give (z : Row) : List Row → Row
  | [] => z
  | f :: fs => give (act z f) fs

theorem manyTest (W l σ z) :
    holds W (inputs l) σ z ↔ ∀ fs, All W (σ 0) l fs →
    ∀ x, good x → (σ 1).holds x → (σ 0).holds (act (give z fs) x) := by
  induction l generalizing z with
  | nil =>
    refine ⟨?_,fun h => h [] trivial⟩
    intro h fs p; cases fs with
    | nil => exact h
    | cons => contradiction
  | cons t l ih =>
    constructor
    · intro h fs p; cases fs with
      | nil => contradiction
      | cons f fs =>
        obtain ⟨c,u,v⟩ := p
        exact (ih _).mp (h _ c ((test _ _ _ _ _).mpr u)) fs v
    · intro h f c u
      exact (ih _).mpr (fun fs v => h (f::fs) ⟨c,(test _ _ _ _ _).mp u,v⟩)

theorem queryTest (W l σ z) : holds W (query l) σ z ↔
    ∀ t : Ty, t.ok 0 → ∀ q, W t q → ∀ fs, All W q l fs →
    ∀ x, good x → (σ 0).holds x → q.holds (act (give (act z (diag (code t))) fs) x) :=
  ⟨fun h _t o q b => (manyTest W l (extendAt 0 q σ) _).mp (h _ o _ b),
   fun h _t o q b => (manyTest W l (extendAt 0 q σ) _).mpr (h _ o _ b)⟩

theorem restrict {W U q l fs} (z : Included U W) (p : All W q l fs) : All U q l fs := by
  induction l generalizing fs with
  | nil => cases fs <;> exact p
  | cons _ _ ih => cases fs with
    | nil => exact p
    | cons f fs => exact ⟨p.1,fewer z p.2.1,ih p.2.2⟩

theorem group {W k l fs} (a : Alphabet W k) (b : 0 < k.length) (h : All W palette l fs)
    (d) (e : most l ≤ d) :
    ∃ z : List Ty, z.length ≤ l.length * k.length ^ d ∧ ∀ i ∉ z, All W (omitOne i) l fs := by
  induction l generalizing fs with
  | nil =>
    cases fs with
    | nil => exact ⟨[],by simp,fun _ _ => trivial⟩
    | cons => contradiction
  | cons p l ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨c,q,u⟩ := h
      rw [most] at e
      obtain ⟨x,r,s⟩ := count a q
      obtain ⟨y,t,v⟩ := ih u (by omega)
      have w : x.length ≤ k.length ^ d :=
        Nat.le_trans r (Nat.pow_le_pow_right b (by omega))
      refine ⟨x++y,?_,?_⟩
      · rw [List.length_append,List.length_cons,Nat.succ_mul]; omega
      intro i m
      simp only [List.mem_append,not_or] at m
      exact ⟨c,s i m.1 f q (same _),v i m.2⟩

theorem spare {W k} {l : List Path} {fs} (a : Alphabet W k) (u : k.Nodup) (m : l.length < k.length)
    (h : All W palette l fs) :
    ∃ i ∈ words k (most l + 1), All W (omitOne i) l fs := by
  have b : 0 < k.length := by omega
  obtain ⟨z,r,s⟩ := group a b h _ (Nat.le_refl _)
  apply Classical.byContradiction; intro p
  have sub : words k (most l + 1) ⊆ z :=
    fun {i} v => Classical.byContradiction (fun w => p ⟨i,v,s i w⟩)
  have e := Nat.le_trans ((nodup u _).length_le_of_subset sub) r
  rw [size,Nat.pow_succ,Nat.mul_comm] at e
  exact Nat.not_lt.mpr e (Nat.mul_lt_mul_of_pos_right m (Nat.pow_pos b))

end F17.Rows
