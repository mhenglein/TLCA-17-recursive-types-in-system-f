import FrontierResearch.BoundArguments.Syntax

/-! Keep the original tests at every external argument. Only
the labels chosen along the initial introductions matter. -/
namespace F17.BoundArguments
open Pure.Model Diagonal Probes
open Tags (Assignment extendAt eval ap cp bot cb initial count)
open Returning (endsAt)

def front (U V : Policy) : Ty → Assignment → D → Prop
  | .var j, σ, x => (σ j).holds x
  | .arr a b, σ, x => ∀ y, Closed y → holds U a σ y → front U V b σ (ap x y)
  | .all t, σ, x => ∀ j, Ty.ok 0 j → ∀ q, V j q → front U V t (extendAt 0 q σ) (ap x (code j))

def exceptLabel (U : Policy) (i : Ty) : Policy := fun j q => U j q ∧ j ≠ i

theorem beginAt {b i w l z k Γ m t} (e : endsAt 0 b) (v : i ∈ l) (r : rigid i)
    (p : Form z k Γ m t) (hz : z = true) (sz : limit m < width i) {τ σ ρ}
    (a : ¬ exposed k Γ m) (o : legal τ) (h : agrees (big (.all b) w l) τ σ)
    (u : avoids i 0 τ) (g : Valid ρ) (s : matchesEnv (big (.all b) w l) σ Γ ρ) :
    front (big (.all b) w l) (exceptLabel (big (.all b) w l) i) t σ (val m (coded τ) ρ) := by
  induction p generalizing τ σ ρ with
  | var | app | inst => contradiction
  | lam _ _ ih =>
    intro x c y
    rw [val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
    apply ih rfl sz a o h u (g.pushD c)
    intro j t m
    cases j with
    | zero => simp at m; subst t; exact y
    | succ j => exact s _ _ m
  | gen _ ih =>
    intro j ok q yes
    rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) (show Closed (code j) from cp _),envEq]
    apply ih rfl sz a _ _ _ g
    · intro y t m
      rw [List.getElem?_map] at m
      obtain ⟨a,x,rfl⟩ := Option.map_eq_some_iff.mp m
      rw [weaken]; exact s _ _ x
    · intro x; cases x with
      | zero => exact ok
      | succ x => exact o x
    · intro x; cases x with
      | zero => exact yes.1
      | succ x => exact h x
    · intro x _
      cases x with
      | zero => exact yes.2
      | succ x => exact u _ (Nat.zero_le _)
  | atom l _ =>
    have y := BoundArguments.sound e v r l sz (fun f => a ((atHead l).mpr f)) o h u g
    exact y (fun j a d => (sandwich (fun _ _ h => h.1) a _ _).2 (s j a d))

end F17.BoundArguments
