import FrontierResearch.BoundArguments.Syntax

namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (extendAt cp eval ap)
open Returning (endsAt)

theorem sound {b i w l z k Γ m t} (e : endsAt 0 b) (v : i ∈ l) (r : rigid i)
    (p : Form z k Γ m t) (sz : limit m < width i) {u d τ σ ρ}
    (a : ¬ uses (.all b) u d k Γ m) (o : legal τ) (h : agrees (big (.all b) w l) τ σ)
    (away : avoids i d τ) (g : Valid ρ) (zero : startEnv Γ ρ)
    (s : env (big (.all b) w l) (small (.all b) w l i) σ u Γ ρ) :
    side (big (.all b) w l) (small (.all b) w l i) z t σ (val m (coded τ) ρ) ∧
    (z = false → ¬ localHead (.all b) u m → holds (big (.all b) w l) t σ (val m (coded τ) ρ)) := by
  let U := big (.all b) w l
  let V := small (.all b) w l i
  have sub : ∀ j q, V j q → U j q := fun _ _ z => z.1
  induction p generalizing u d τ σ ρ with
  | var p =>
    have y := s _ _ p
    exact ⟨y.1,fun _ => y.2⟩
  | app _ _ lf lx =>
    rw [limit,Nat.max_lt] at sz
    have f := lf sz.1 (fun m => a (.inl m)) o h away g zero s
    have x := (lx sz.2 (fun m => a (.inr m)) o h away g zero s).1
    exact ⟨f.1 _ (closedVal _ (valid _) g) x,
      fun _ no => f.2 rfl no _ (closedVal _ (valid _) g) ((sandwich sub _ _ _).1 x)⟩
  | @inst k Γ f t q lft _ ih =>
    rw [limit,Nat.max_lt] at sz
    have head := ih sz.1 (fun m => a (.inl m)) o h away g zero s
    rw [val,packed o]
    have normal (no : ¬ localHead (.all b) u (.inst f t)) :=
      direct o h (a := t) (fun z => no (.inr z)) (head.2 rfl (fun y => no (.inl y)))
    refine ⟨?_,fun _ => normal⟩
    by_cases y : localHead (.all b) u (.inst f t)
    · apply applyAt e v r o h away sz.2 _ head.1
      intro j eq lt
      have mark : localHead (.all b) u f := Or.resolve_right y fun z => z.1 ⟨j,eq⟩
      exact Classical.byContradiction fun z => a (.inr ⟨mark,j,q,eq,lt,lft.typed,z⟩)
    exact (sandwich sub _ _ _).2 (normal y)
  | lam _ _ ih =>
    refine ⟨?_,by simp⟩
    intro x c y
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
    refine (ih (u := u+1) sz a o h away (g.pushD c) (zero.push _ _) ?_).1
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
    refine (ih (d := d+1) sz a ?_ ?_ ?_ g zero.lift ?_).1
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
      rw [shift,weaken]; exact s _ _ x
  | @input k Γ j t _ len =>
    obtain ⟨l,le,z⟩ := zero
    have wj : j = l := by omega
    rw [val,wj,z]
    exact ⟨empty _ _ _ _ _,by simp⟩
  | atom _ ih => exact ⟨(ih sz a o h away g zero s).1,by simp⟩

end F17.BoundArguments
