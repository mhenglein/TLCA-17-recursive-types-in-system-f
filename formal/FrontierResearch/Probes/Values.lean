import FrontierResearch.Probes.Supply

/-! A value that responds at just one structural tag. -/
namespace F17.Probes
open Pure.Model Diagonal
open Tags (Can extendAt bot cb cp ap initial point tiny)
open Returning (endsAt)
open Fibre (hi)

def top : Can := ⟨fun _ => True,trivial⟩

def spike (i) := point (.arr [key i] .ground)

theorem onTag (i) : ap (spike i) (code i) = hi := by
  apply Tags.supply _ _ (cp _)
  simp [Fits]
  exact Ent.refl

theorem offTag {j i} (h : j ≠ i) : ap (spike i) (code j) = bot :=
  Tags.miss _ _ (cp _) (fun e => h ((hit _ _).mp (e (key i) (by simp))))

def big (n : Ty) (w : D) (l : List Ty) : Policy := fun t q =>
  t = n → q.holds w ∨ ∃ i ∈ l, q.holds (spike i)

def small (n : Ty) (w : D) (l : List Ty) (i : Ty) : Policy := fun t q => big n w l t q ∧ (t = i → q = top)

theorem auto {t σ j} (e : endsAt j t) (p : σ j = top) (W y) :
    holds W t σ y := by
  induction t generalizing σ j y with
  | var k =>
    simp [endsAt] at e
    rw [holds,e,p]
    trivial
  | arr a b _ u => exact fun _ _ _ => u e p _
  | all b u =>
    intro i _ q _; exact u (j := j+1) e (σ := extendAt 0 q σ) p _

theorem noClosedEnd {t d} (o : Ty.ok d t) (j) (v : d ≤ j) : ¬ endsAt j t := by
  induction t generalizing d j with
  | var k =>
    intro e
    simp [endsAt] at e
    exact Nat.not_lt_of_ge v (e ▸ o)
  | arr a b _ p => exact p o.2 j v
  | all b p => exact p o (j+1) (Nat.succ_le_succ v)

theorem filledEnd {τ} (h : legal τ) (a d) {j} (u : j < d)
    (v : endsAt j (fill τ a d)) : endsAt j a := by
  induction a generalizing d j with
  | var k =>
    by_cases e : k < d
    · rwa [fill,if_pos e] at v
    rw [fill,if_neg e] at v
    exact False.elim (noClosedEnd (h _) _ (Nat.zero_le _) v)
  | arr _ b _ p => exact p d u v
  | all b p => exact p (d+1) (Nat.succ_lt_succ u) v

theorem accepts {b a} (u : endsAt 0 b) (p : pattern (.all b) a) (w l i σ) :
    holds (small (.all b) w l i) a σ (spike i) := by
  obtain ⟨k,τ,e,f⟩ := p
  cases a with
  | var j => exact False.elim (k ⟨j,rfl⟩)
  | arr a c => contradiction
  | all c =>
    have r : endsAt 0 c := filledEnd e _ 1 (Nat.zero_lt_succ _) (by rwa [Ty.all.inj f])
    intro j _ q z
    by_cases y : j = i
    · exact auto r (σ := extendAt 0 q σ) (z.2 y) _ _
    rw [offTag y]
    exact basic _ _ _

theorem excludes {i n w l b} (o : Ty.ok 0 i) (e : i ≠ n)
    (p : holds (big n w l) (.all b) initial (spike i)) : False := by
  have u := p i o tiny (fun z => False.elim (e z))
  rw [onTag,Tags.same] at u
  exact rejects (W := big n w l) o (fun z => False.elim (e z)) b u

end F17.Probes
