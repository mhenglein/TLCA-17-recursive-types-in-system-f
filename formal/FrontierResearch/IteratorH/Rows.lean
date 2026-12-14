import FrontierResearch.IteratorH.Typing

/-! At an ordinary label a single spare row may be changed provided
all supported pairs remain supported. Private columns are fixed. -/
namespace F17.Layered.IteratorH.Second
open Pure.Model PairLaw
open PairLaw.Filtered (filterPair)
open Tags (Can)
open Cofinal (total)

def supports (p : Can) (e : Column) (q : Binary) (x y : D) :=
  p.holds x ∧ (∀ r, (e r).holds x) ∧ q.holds x y

structure Rows (W : PairLaw.Policy) : Prop where
  fixed : ∀ {t i p e q}, W t i p e q → i ≠ 0 →
    ∃ k, i = k+2 ∧ p = Tags.tiny ∧ e = special k
  change : ∀ {t i p e q s g v}, W t i p e q →
    (∀ r, r ≠ s → g r = e r) → (i ≠ 0 → g = e) →
    (∀ x y, supports p e q x y → supports p g v x y) → W t i p g v

def edit (i : Nat) (e : Column) (s : Nat) (a : Can) : Column :=
  fun r => if i = 0 ∧ r = s then a else e r
def spare (s : Nat) := ∀ j, s ≠ row j
def meet (b d : Can) : Can := ⟨fun x => b.holds x ∧ d.holds x,b.base,d.base⟩

variable {W : PairLaw.Policy} {j i s : Nat} {t : Ty} {p b d : Can} {e : Column} {q : Binary}

theorem old {r} (n : r ≠ s) (i e a) : edit i e s a r = e r := by simp [edit,n]
theorem same (n : i ≠ 0) (e s a) : edit i e s a = e := by funext r; simp [edit,n]

theorem Rows.alter (w : Rows W) (h : W t i p e q) {a : Can} {v : Binary}
    (f : ∀ x y, supports p e q x y → a.holds x ∧ v.holds x y) :
    W t i p (edit i e s a) v := by
  apply w.change (s := s) h (fun _ u => old u _ _ _) (fun n => same n _ _ _)
  intro x y k
  refine ⟨k.1,?_,(f _ _ k).2⟩
  intro r
  simp only [Second.edit]
  split
  · exact (f _ _ k).1
  exact k.2.1 _

theorem Rows.keep (w : Rows W) (h : W t i p e q) {v : Binary}
    (f : ∀ x y, supports p e q x y → v.holds x y) : W t i p e v :=
  w.change (s := 0) h (fun _ _ => rfl) (fun _ => rfl) fun x y k => ⟨k.1,k.2.1,f x y k⟩

theorem Rows.atSpare (w : Rows W) (h : W t i p e q) (n : i ≠ 0) (u : spare s) :
    e s = p := by
  obtain ⟨l,_,rfl,rfl⟩ := w.fixed h n
  exact if_neg (u l)

theorem Rows.away (w : Rows W) (h : W t i p e q) (n : i ≠ 0) (m : i ≠ j+2) :
    e (row j) = p := by
  obtain ⟨l,rfl,rfl,rfl⟩ := w.fixed h n
  have hne : row j ≠ row l := by unfold row; omega
  exact if_neg hne

theorem Rows.atHit (w : Rows W) (h : W t i p e q) (v : i = j+2) :
    e (row j) = total := by
  obtain ⟨l,eq,_,rfl⟩ := w.fixed h (by omega)
  have : l = j := by omega
  subst l
  exact if_pos rfl

theorem Rows.first (w : Rows W) (h : allow W j t i p e b d q) (s) :
    W t i p (edit i e s b) (filterPair b d q) :=
  w.alter h.1 fun _ _ k => ⟨k.2.2.1,k.2.2⟩

theorem Rows.inner (w : Rows W) (h : allow W j t i p e b d q) (s) :
    W t i p (edit i e s (meet (e s) (meet b d))) (filterPair b d q) :=
  w.alter h.1 fun _ _ k => ⟨⟨k.2.1 s,k.2.2.1,k.2.2.2.1⟩,k.2.2⟩

theorem Rows.fromFirst (w : Rows W) (h : allow W j t i p e b d q)
    (u : spare s) {x} (v : b.holds x) (z : d.holds x) : (edit i e s b s).holds x := by
  by_cases n : i = 0
  · simpa [Second.edit,n] using v
  rw [same n,w.atSpare h.1 n u]
  by_cases a : i = j+2
  · obtain ⟨_,_,rfl,_⟩ := w.fixed h.1 n
    exact (h.2.1 a).2 ▸ z
  exact (h.2.2 n a).1 ▸ v

theorem Rows.intoInner (w : Rows W) (h : allow W j t i p e b d q)
    (u : spare s) {x} (v : (edit i e s (meet (e s) (meet b d)) s).holds x) :
    b.holds x ∧ d.holds x := by
  by_cases n : i = 0
  · rw [show edit i e s (meet (e s) (meet b d)) s = meet (e s) (meet b d) from if_pos ⟨n,rfl⟩] at v
    exact v.2
  rw [same n,w.atSpare h.1 n u] at v
  by_cases a : i = j+2
  · obtain ⟨_,_,rfl,_⟩ := w.fixed h.1 n
    rw [(h.2.1 a).1,(h.2.1 a).2]
    exact ⟨trivial,v⟩
  obtain ⟨rfl,rfl|rfl⟩ := h.2.2 n a
  · exact ⟨v,v⟩
  exact ⟨v,trivial⟩

def extra (j i : Nat) (p : Can) := if i = 0 ∨ i = j+2 then total else p
def reader (j i : Nat) (p : Can) := if i = j+2 then total else p

theorem Rows.result (w : Rows W) (h : W t i p e q) (j) (u : spare s) :
    allow W j t i p (edit i e s total) (extra j i p) (e s) q := by
  refine ⟨w.alter h ?_,?_,?_⟩
  · intro x y k
    refine ⟨trivial,?_,k.2.1 _,k.2.2⟩
    unfold extra
    split
    · trivial
    exact k.1
  · intro a
    obtain ⟨_,_,rfl,_⟩ := w.fixed h (by omega)
    exact ⟨if_pos (.inr a),w.atSpare h (by omega) u⟩
  · intro n a
    exact ⟨if_neg (by simp [a,n]),.inl (w.atSpare h n u)⟩

theorem relax {x} (v : p.holds x) (j i) : (reader j i p).holds x := by
  unfold reader
  split
  · trivial
  exact v

theorem Rows.reuse (w : Rows W) (h : W t i p e q) (j) :
    allow W j t i p e (reader j i p) p q := by
  refine ⟨w.keep h (fun _ _ k => ⟨relax k.1 _ _,k.1,k.2.2⟩),?_,?_⟩
  · intro a
    obtain ⟨_,_,rfl,_⟩ := w.fixed h (by omega)
    exact ⟨if_pos a,rfl⟩
  exact fun _ a => ⟨if_neg a,.inl rfl⟩

theorem Rows.outer (w : Rows W) (h : W t i p e q) (m : i ≠ j+2) :
    allow W j t i p e p total q :=
  ⟨w.keep h (fun _ _ k => ⟨k.1,trivial,k.2.2⟩),fun a => False.elim (m a),
    fun _ _ => ⟨rfl,.inr rfl⟩⟩

theorem retain {u : Nat} {x} (v : (edit i e s (meet (e s) (meet b d)) u).holds x) :
    (e u).holds x := by
  simp only [Second.edit] at v
  split at v
  · next h =>
      rw [h.2]
      exact v.1
  exact v

end F17.Layered.IteratorH.Second
