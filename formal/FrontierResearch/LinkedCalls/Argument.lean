import FrontierResearch.LinkedCalls.Apply

/-! The two interpretations are needed only within one term argument.
The variables in scope before that argument retain the ordinary test. -/
namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (extendAt cp eval ap)

theorem ordinary {n w τ σ f a b} (o : legal τ) (h : agrees (main n w) τ σ)
    (no : ¬ pattern n a) (v : holds (main n w) (.all b) σ f) :
    holds (main n w) (Ty.put 0 a b) σ (ap f (code (fill τ a 0))) := by
  rw [Diagonal.substitute]
  apply v _ (filledClosed o _ _)
  by_cases z : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := z
    simpa [fill,interp,holds] using h j
  exact fun y => False.elim (no ⟨z,τ,o,y⟩)

theorem argument {n i w z k Γ m t} (e : w ≠ Fibre.hi) (v : Fresh n i)
    (p : Form z k Γ m t) (sz : limit m < width i) {u d τ σ ρ}
    (a : ¬ uses n u d k Γ m) (quiet : ¬ contains (external n) k Γ m)
    (o : legal τ) (h : agrees (main n w) τ σ)
    (away : avoids i d τ) (g : Valid ρ) (zero : startEnv Γ ρ)
    (s : env (main n w) (privateAt n w i) σ u Γ ρ) :
    side (main n w) (privateAt n w i) z t σ (val m (coded τ) ρ) ∧
    (z = false → ¬ localHead n u m → holds (main n w) t σ (val m (coded τ) ρ)) := by
  let U := main n w
  let V := privateAt n w i
  have sub : ∀ j q, V j q → U j q := fun _ _ z => z.1
  induction p generalizing u d τ σ ρ with
  | var p =>
    have y := s _ _ p
    exact ⟨y.1,fun _ => y.2⟩
  | app _ _ lf lx =>
    rw [limit,Nat.max_lt] at sz
    have f := lf sz.1 (fun m => a (.inl m)) (fun m => quiet (.inl m)) o h away g zero s
    have x := (lx sz.2 (fun m => a (.inr m)) (fun m => quiet (.inr m)) o h away g zero s).1
    exact ⟨f.1 _ (closedVal _ (valid _) g) x,
      fun _ no => f.2 rfl no _ (closedVal _ (valid _) g) ((sandwich sub _ _ _).1 x)⟩
  | @inst k Γ f t q lft _ ih =>
    rw [limit,Nat.max_lt] at sz
    have head := ih sz.1 (fun m => a (.inl m)) (fun m => quiet (.inl m)) o h away g zero s
    rw [val,packed o]
    have normal (no : ¬ localHead n u (.inst f t)) :=
      ordinary o h (a := t) (fun z => no (.inr z)) (head.2 rfl (fun y => no (.inl y)))
    refine ⟨?_,fun _ => normal⟩
    by_cases y : localHead n u (.inst f t)
    · apply LinkedCalls.applyAt e v o h away sz.2 _ (fun b => quiet (.inr ⟨q,lft.typed,b⟩)) head.1
      intro j eq lt
      have mark : localHead n u f := Or.resolve_right y fun z => z.1 ⟨j,eq⟩
      exact Classical.byContradiction fun z => a (.inr ⟨mark,j,q,eq,lt,lft.typed,z⟩)
    exact (sandwich sub _ _ _).2 (normal y)
  | lam _ _ ih =>
    refine ⟨?_,by simp⟩
    intro x c y
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
    refine (ih (u := u+1) sz a quiet o h away (g.pushD c) (zero.push _ _) ?_).1
    intro j t m
    cases j with
    | zero => simp at m; subst t; exact ⟨y,by simp⟩
    | succ j =>
      have old := s j t m
      exact ⟨old.1,fun no => old.2 (fun lt => no (Nat.succ_lt_succ lt))⟩
  | gen _ ih =>
    refine ⟨?_,by simp⟩
    intro j ok q yes
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code j) from cp _),envEq]
    refine (ih (d := d+1) sz a quiet ?_ ?_ ?_ g zero.lift ?_).1
    · intro x; cases x with
      | zero => exact ok
      | succ x => exact o x
    · intro x; cases x with
      | zero => exact yes
      | succ x => exact h x
    · intro x lt; cases x with
      | zero => omega
      | succ x => exact away _ (Nat.le_of_succ_le_succ lt)
    · intro y t m
      rw [List.getElem?_map] at m
      obtain ⟨a,x,rfl⟩ := Option.map_eq_some_iff.mp m
      rw [BoundArguments.shift,weaken]; exact s _ _ x
  | @input k Γ j t _ len =>
    obtain ⟨l,le,z⟩ := zero
    have wj : j = l := by omega
    rw [val,wj,z]
    exact ⟨empty _ _ _ _ _,by simp⟩
  | atom _ ih => exact ⟨(ih sz a quiet o h away g zero s).1,by simp⟩

end F17.LinkedCalls
