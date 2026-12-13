import FrontierResearch.Arrays.Relation

/-! The typing test is simultaneous, while term application is
computed independently at each coordinate. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code fill legal raw base coded tag val legalBase envEq packed filledClosed
  valid finVal closedVal literal other differs)
open Finite (pick compound mark)
open Tags (ap cp eval bot)

def top : Can := ⟨fun _ _ => True,fun _ => trivial,fun _ h => h⟩
def initial : Assignment := fun _ => top
def agrees (W : Policy) (τ : Nat → Diagonal.Assign) (σ : Assignment) :=
  ∀ i, W (fun j => τ j i) (σ i)

theorem independent {t : Ty} (h : t.ok 0) (W σ τ) : holds W t σ = holds W t τ := by
  suffices e : ∀ a d, Ty.ok d a → ∀ b c : Assignment, (∀ i, i < d → b i = c i) →
      holds W a b = holds W a c from e t 0 h σ τ (by intro i v; omega)
  intro a
  induction a with
  | var i => intro d o b c p; simp [holds,p i o]
  | arr a b u v => intro d o r s p; simp [holds,u d o.1 _ _ p,v d o.2 _ _ p]
  | all b p =>
    intro d o r s v
    have g (q) : holds W b (extendAt 0 q r) = holds W b (extendAt 0 q s) := by
      apply p _ o
      intro i m
      cases i with
      | zero => rfl
      | succ i => exact v i (Nat.lt_of_succ_lt_succ m)
    simp only [holds,g]


structure Ready (n : Ty) (W : Policy) : Prop where
  free : ∀ q, W (fixed (other n)) q
  special : W (fixed n) (interp W n initial)

theorem allowed {n W} (o : Ty.ok 0 n) (u : Ready n W)
    {τ σ} (l : ∀ j : Nat, legal (τ j)) (h : agrees W τ σ) (a : Ty) :
    validTag (fun j => fill (τ j) (pick n a) 0) ∧
    W (fun j => fill (τ j) (pick n a) 0) (interp W a σ) := by
  refine ⟨fun j => filledClosed (l j) _ _,?_⟩
  by_cases v : ∃ j, a = Ty.var j
  · obtain ⟨i,rfl⟩ := v
    simpa [pick,interp,fill,holds] using h i
  rw [compound v]
  split
  · subst a
    simp only [literal o,show interp W n σ = interp W n initial by
      unfold interp; congr 1; exact independent o _ _ _]
    exact u.special
  · simp only [literal (differs n).1]
    exact u.free _


theorem typing {n W} (o : Ty.ok 0 n) (u : Ready n W) {k Γ m t} (p : Has k Γ m t)
    {τ σ ρ stage} (l : ∀ j : Nat, legal (τ j)) (h : agrees W τ σ) (r : ∀ j, Valid (ρ j)) (v : matchesEnv W σ stage Γ ρ) :
    holds W t σ stage (fun j => val (mark n m) (coded (τ j.1)) (ρ j)) := by
  induction p generalizing τ σ ρ stage with
  | var e => exact v _ _ e
  | app _ _ a b => exact a l h r v _ (stay _) _ (fun j => closedVal _ (valid (τ j.1)) (r j)) (b l h r v)
  | @lam k Γ a b m _ _ ih =>
    intro time le x hx w
    have e : act (fun j => val (mark n (.lam a m)) (coded (τ j.1)) (ρ j)) x =
        fun j => val (mark n m) (coded (τ j.1)) (push (x j) (ρ j)) := by
      funext j; exact eval (finVal _ (Tags.fixed _) (Tags.change _)) (hx j)
    rw [e]
    apply ih l h (fun j => (r j).pushD (hx j))
    intro i t eq
    cases i with
    | zero => simp at eq; subst t; exact w
    | succ j => exact later le (v _ _ eq)
  | @inst k Γ f a b _ _ ih =>
    simp only [mark,val,packed (l _),substitute]
    have m := allowed o u l h a
    exact ih l h r v _ (stay _) _ m.1 _ m.2
  | @gen k Γ m b _ ih =>
    intro time le i g c w
    have e : act (fun j => val (mark n (.gen m)) (coded (τ j.1)) (ρ j)) (markTag i) =
        fun j => val (mark n m) (push (code (i j.1)) (coded (τ j.1))) (ρ j) := by
      funext j; exact eval (finVal _ (Tags.change _) (Tags.fixed _)) (cp _)
    rw [e]; simp only [envEq]
    apply ih (τ := fun j => Diagonal.extend (i j) (τ j)) _ _ r
    · intro j a s
      rw [List.getElem?_map] at s
      obtain ⟨b,x,y⟩ := Option.map_eq_some_iff.mp s
      subst a
      rw [weaken]; exact later le (v j b x)
    · intro m j; cases j with
      | zero => exact g m
      | succ j => exact l m j
    · intro j; cases j with
      | zero => exact w
      | succ j => exact h j

theorem typed {n W m t} (o : Ty.ok 0 n) (u : Ready n W) (p : Has 0 [] m t) :
    holds W t initial start (diag (raw n (mark n m))) :=
  typing o u p (τ := fun _ => base n) (fun _ => legalBase n) (fun _ => u.free _)
    (fun _ => Stream.Raw.valid) (by intro i a e; simp at e)

end F17.Arrays
