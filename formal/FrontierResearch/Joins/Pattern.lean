import FrontierResearch.Joins.Probe

/-! A closed substitution cannot create a path to a locally bound
variable. It may change argument types along that path. -/
namespace F17.Joins
open Pure.Model Diagonal
open Returning (endsAt)
open Probes (top filledEnd noClosedEnd)

theorem runFilled {j a} (e : endsAt j a) (τ d x) (b : j < d) : run (fill τ a d) x = run a x := by
  induction a generalizing j d x with
  | var k =>
    simp [endsAt] at e
    subst k
    rw [fill,if_pos b]
  | arr _ _ _ ih => exact ih e _ _ b
  | all _ ih => exact ih e _ _ (Nat.succ_lt_succ b)

theorem probeFilled {u v τ} (z : fill τ v 2 = u) (e : endsAt 1 v) (l i) :
    probe u l i = probe v l i := by
  subst u
  have g : ∀ x, run (fill τ v 2) x = run v x := fun x => runFilled e τ 2 x (Nat.lt_succ_self _)
  unfold probe reply
  simp only [g]

theorem head {τ k d t j} (h : legal τ) (e : endsAt j t)
    (r : fill τ (.var k) d = t) : t = Ty.var k := by
  rw [fill] at r
  split at r
  · exact r.symm
  · subst t
    exact False.elim (noClosedEnd (h _) _ (Nat.zero_le _) e)

theorem shape {a u} (e : endsAt 1 u) (p : pattern (carrier u) a) (l i) :
    ∃ v, a = carrier v ∧ endsAt 1 v ∧ probe u l i = probe v l i := by
  obtain ⟨z,τ,h,g⟩ := p
  cases a with
  | var j => exact False.elim (z ⟨j,rfl⟩)
  | arr => contradiction
  | all b =>
    have m := Ty.all.inj g
    cases b with
    | var j =>
      have a := head h (show endsAt 0 (.arr (.all u) (.var 0)) from rfl) m
      contradiction
    | all => contradiction
    | arr c t =>
      obtain ⟨d,f⟩ := Ty.arr.inj m
      have t0 : t = Ty.var 0 := by
        cases t with
        | var k => exact (head h (show endsAt 0 (.var 0) from rfl) f).symm
        | _ => contradiction
      subst t
      cases c with
      | var j =>
        have w := head h (show endsAt 0 (.all u) from e) d
        contradiction
      | arr => contradiction
      | all v =>
        have y := Ty.all.inj d
        have b := filledEnd h v 2 (Nat.lt_succ_self 1) (by rw [y]; exact e)
        exact ⟨v,rfl,b,probeFilled y b _ _⟩

theorem acceptsPattern {u a l i W σ} (h : ∀ s, W s top) (o : ∀ j ∈ l, Ty.ok 0 j)
    (e : endsAt 1 u) (k : ∀ c, W i c → reduced l c) (p : pattern (carrier u) a) :
    holds W a σ (probe u l i) := by
  obtain ⟨v,rfl,b,r⟩ := shape e p l i
  rw [r]
  exact accepts h o b k

end F17.Joins
