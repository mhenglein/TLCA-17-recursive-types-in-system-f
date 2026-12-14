import FrontierResearch.ErasedArguments.Term

/-! Componentwise Booleans. An interval starting at offset o uses
the same Boolean at local i as the original row at o+i. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)


def boolean (b : Bool) : Tm :=
  .gen (.lam (.var 0) (.lam (.var 0) (.var (if b then 1 else 0))))

theorem booleanHas (b) : Has 0 [] (boolean b) two := by
  cases b <;> exact .gen (.lam (Nat.zero_lt_succ _) (.lam (Nat.zero_lt_succ _) (.var rfl)))

def bit (b) := val (boolean b) empty empty
theorem validBit (b) : valid (bit b) := validVal _ clean clean

theorem pick (b : Bool) {a x y} (ca : valid a) (cx : valid x) (cy : valid y) :
    act (act (act (bit b) a) x) y = if b then x else y := by
  rw [bit,boolean,SwappedModels.gen _ _ _ ca,lam _ _ _ _ cx,lam _ _ _ _ cy]
  cases b <;> rfl

structure Window where
  span : Nat
  root : Nat
  offset : Nat

def on (w : Window) (r i : Nat) := w.root ≤ w.offset + i + w.span*r

instance (w r i) : Decidable (on w r i) := by unfold on; infer_instance

def switches (w : Window) (r : Nat) : Row :=
  fun i => bit (decide (on w r i)) i

theorem validSw (w r) : valid (switches w r) := fun i => validBit _ i

def args (w : Window) : EnvR
  | 0 => zero
  | r+1 => switches w r

theorem argsGood (w) : good (args w)
  | 0 => vz
  | _+1 => validSw _ _

def ready (w : Window) (k : Nat) (ρ : EnvR) := ρ k = zero ∧
  ∀ r, ρ (k+(r+1)) = switches w r

theorem readyArgs (w) : ready w 0 (args w) := ⟨rfl,fun r => by rw [Nat.zero_add]; rfl⟩

theorem ready.push {w k ρ} (p : ready w k ρ) (x) : ready w (k+1) (front x ρ) := by
  refine ⟨p.1, fun r => ?_⟩
  rw [show k+1+(r+1) = (k+(r+1))+1 by omega,tail,p.2]

theorem picked {w k ρ} (p : ready w k ρ) {ξ}
    (g : good ξ) (u : good ρ) (r a x y i) :
    val (choose k r a x y) ξ ρ i =
      if on w r i then val x ξ ρ i else val y ξ ρ i := by
  simp only [choose,val,p.2]
  have h := congrFun (pick (decide (on w r i)) (validTag a g)
    (validVal x g u) (validVal y g u)) i
  simp only [decide_eq_true_eq] at h
  rw [apply_ite (fun z : Row => z i)] at h
  simp only [act,switches] at h ⊢
  exact h

theorem atBottom {w k ρ} (p : ready w k ρ) (ξ a) :
    val (.inst (.var k) a) ξ ρ = zero := by
  rw [val,val,p.1]
  exact funext fun i => feedBot _ _

theorem paramsPass (w n W) : env n W init (params t) (args w) := by
  rintro (_|r) u h
  · simp [params] at h; subst u; exact allZero _ _ _ _
  have l : r < depth t + 1 := by
    simpa [params] using (List.getElem?_eq_some_iff.mp h).choose
  simp [params,l] at h; subst u
  intro p e
  exact typed (booleanHas (decide (on w r (n-p.length)))) clean clean
    (allowedInit n W) (by intro i a s; simp at s) p e

end F17.ErasedArguments
