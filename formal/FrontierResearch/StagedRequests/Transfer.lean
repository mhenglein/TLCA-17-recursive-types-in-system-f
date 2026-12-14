import FrontierResearch.StagedRequests.Split

/-! Transfer all the actual arguments of one failed test. Each
argument may be examined at a different stage. -/
namespace F17.StagedRequests
open Pure.Model Growth
open Instances (sign)
open Diagonal (code safe)

def simple (k : Nat) : Ty → Prop
  | .var i => i = k
  | .arr a b => simple k a ∧ simple k b
  | .all _ => False

def domains (k : Nat) : Ty → Prop
  | .var _ => True
  | .arr a b => (sign false k a ∨ simple k a) ∧ domains k b
  | .all b => domains (k+1) b

theorem vary {W : Policy} {c d : Can} (sub : ∀ n x, c.holds n x → d.holds n x)
    (t : Ty) (ρ j n x) :
    (sign true j t → holds W t (extendAt j c ρ) n x → holds W t (extendAt j d ρ) n x) ∧
    (sign false j t → holds W t (extendAt j d ρ) n x → holds W t (extendAt j c ρ) n x) := by
  induction t generalizing ρ j n x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _ _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · exact fun p f m e u g r => (hb _ _ _ _).1 p.2 (f m e _ g ((ha _ _ _ _).2 p.1 r))
    · exact fun p f m e u g r => (hb _ _ _ _).2 p.2 (f m e _ g ((ha _ _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f m e i a q l
      rw [← next]
      exact (ih _ _ _ _).1 p (by rw [next]; exact f m e i a q l)
    · intro p f m e i a q l
      rw [← next]
      exact (ih _ _ _ _).2 p (by rw [next]; exact f m e i a q l)

theorem translate {k t} (s : simple k t) (W σ) :
    ∃ p, ∀ q, holds W t (extendAt k q σ) = accepts q p := by
  induction t with
  | var i =>
    change i = k at s
    subst i
    exact ⟨.atom,fun q => by funext m x; simp [accepts,holds,extendAt]⟩
  | arr a b ha hb =>
    obtain ⟨p,hp⟩ := ha s.1
    obtain ⟨r,hr⟩ := hb s.2
    exact ⟨.fn p r,fun q => by funext m x; simp only [accepts,holds,hp,hr]⟩
  | all => contradiction

variable {W : Policy} {σ : Assignment} {k m : Nat} {t : Ty} {y : Row}

theorem transfer (s : sign false k t ∨ simple k t) (c : good y)
    (v : holds W t (extendAt k full σ) m y) :
    ∃ d, ∀ b, d ≤ b → holds W t (extendAt k (band b) σ) m y := by
  rcases s with s|s
  · exact ⟨0,fun _ _ => (vary (W := W) (fun _ _ h => includes h) t σ k m y).2 s v⟩
  obtain ⟨p,u⟩ := translate s W σ
  simp only [u] at v ⊢
  exact eventually c v

theorem failure (s : domains k t)
    (v : ¬ holds W t (extendAt k full σ) m y) :
    ∃ d, ∀ b, d ≤ b → ¬ holds W t (extendAt k (band b) σ) m y := by
  induction t generalizing k m σ y with
  | var i =>
    refine ⟨0,fun b _ h => v ?_⟩
    by_cases e : i = k
    · subst i
      simp only [holds,extendAt,Nat.lt_irrefl,↓reduceIte] at h ⊢
      exact includes h
    simpa [holds,extendAt,e] using h
  | arr a t _ ih =>
    have z : ∃ r, m ≤ r ∧ ∃ x, good x ∧ holds W a (extendAt k full σ) r x ∧
        ¬ holds W t (extendAt k full σ) r (act y x) := by
      apply Classical.byContradiction
      intro bad
      exact v fun r e x c u => Classical.byContradiction fun f => bad ⟨r,e,x,c,u,f⟩
    obtain ⟨r,e,x,c,u,f⟩ := z
    obtain ⟨d,p⟩ := transfer s.1 c u
    obtain ⟨g,q⟩ := ih s.2 f
    exact ⟨max d g,fun b l h => q b (by omega) (h r e x c (p b (by omega)))⟩
  | all t ih =>
    have z : ∃ r, m ≤ r ∧ ∃ i : Ty, i.ok 0 ∧ ∃ q, W i q ∧
        ¬ holds W t (extendAt 0 q (extendAt k full σ)) r (act y (diag (code i))) := by
      apply Classical.byContradiction
      intro bad
      exact v fun r e i o q u => Classical.byContradiction fun f => bad ⟨r,e,i,o,q,u,f⟩
    obtain ⟨r,e,i,o,q,u,f⟩ := z
    rw [← next] at f
    obtain ⟨d,g⟩ := ih (k := k+1) s f
    exact ⟨d,fun b z h => g b z (by rw [next]; exact h r e i o q u)⟩

theorem bands (s : domains k t) (h : ∀ b, holds W t (extendAt k (band b) σ) m y) :
    holds W t (extendAt k full σ) m y := by
  apply Classical.byContradiction
  intro v
  obtain ⟨d,g⟩ := failure s v
  exact g d (Nat.le_refl _) (h d)

end F17.StagedRequests
