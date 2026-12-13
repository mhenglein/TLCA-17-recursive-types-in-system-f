import FrontierResearch.Instances.Variance

namespace F17.Instances
open Pure.Model Square Fibre
open Tags (codes bot cb ap apBot point cp closedAp)
open Tags (val eval finVal change fixed closedVal tag)

/-- k is the number of type binders in the term above this site. -/
def raiseBy : Nat → Ty → Ty
  | 0, t => t
  | k+1, t => (raiseBy k t).liftAt 0

def accepts (us : List Ty) (k : Nat) (a : Ty) : Prop :=
  (∃ i, a = .var i) ∨ (∃ t ∈ us, uniform t ∧ a = raiseBy k t)

/-- The list records the fixed instances, without local binders.
Only type applications have to pass a test. -/
def uses (us : List Ty) (k : Nat) : Tm → Prop
  | .var _ => True
  | .app f x => uses us k f ∧ uses us k x
  | .lam _ b => uses us k b
  | .inst f a => uses us k f ∧ accepts us k a
  | .gen b => uses us (k+1) b

def fits (k : Nat) (σ : Assignment) := ∀ i, k ≤ i → σ i = least

theorem outer {k σ} (s : fits k σ) (W t) :
    interp W (raiseBy k t) σ = interp W t start := by
  induction k generalizing σ with
  | zero =>
    have a : σ = start := funext (fun i => s _ (Nat.zero_le i))
    rw [a]; rfl
  | succ k ih =>
    let τ := fun i => σ (i+1)
    have f : fits k τ := fun i p => s _ (Nat.succ_le_succ p)
    have a : σ = extendAt 0 (σ 0) τ := by funext i; cases i <;> rfl
    rw [← ih f, a, raiseBy]
    unfold interp; congr 1; exact weaken _ _ _ _ _

theorem permitted {us k a ξ σ} (s : fits k σ) (l : compatible (table (tests us)) ξ σ)
    (h : accepts us k a) :
    ∃ i, table (tests us) i (interp (table (tests us)) a σ) ∧ tag a ξ = codes.get i := by
  obtain ⟨i,wi,e⟩ := Tags.allowedTag (z := codes) (W := three)
    (by unfold three; decide) (fun j => by
      obtain ⟨v,m,r⟩ := l j
      exact ⟨v,m.1,r⟩) a
  refine ⟨i,⟨wi,?_⟩,e⟩
  rcases h with ⟨j,rfl⟩|⟨u,m,p,rfl⟩
  · have eq : interp (table (tests us)) (.var j) σ = σ j := rfl
    rw [eq]
    obtain ⟨_,w,_⟩ := l j
    exact w.2
  · rw [outer s]
    exact hasEntry m p

/-- The new premise at a type application supplies exactly the pair
needed by the unchanged substitution lemma. -/
theorem typing {n Γ m t} (h : Has n Γ m t) {us k} (a : uses us k m)
    {ξ ρ σ} (g : Valid ξ) (r : ∀ j, Valid (ρ j))
    (l : compatible (table (tests us)) ξ σ) (s : fits k σ)
    (p : matchesEnv (table (tests us)) σ Γ ρ) :
    holds (table (tests us)) t σ (fun j => val m ξ (ρ j)) := by
  induction h generalizing k ξ ρ σ with
  | var h => exact p _ _ h
  | app _ _ hf hx =>
    exact hf a.1 g r l s p _ (fun j => closedVal _ g (r j)) (hx a.2 g r l s p)
  | @lam n Γ t u b _ _ hb =>
    intro X hx q
    have e : act (fun j => val (.lam t b) ξ (ρ j)) X =
        fun j => val b ξ (push (X j) (ρ j)) := by
      funext j; exact eval (finVal _ (fixed ξ) (change (ρ j))) (hx j)
    rw [e]
    apply hb a g (fun j => (r j).pushD (hx j)) l s
    intro i t hi
    cases i with
    | zero => simp at hi; subst t; exact q
    | succ j => exact p j t hi
  | @inst n Γ f u b hf _ ih =>
    obtain ⟨i,hi,eq⟩ := permitted s l a.2
    simp only [val,eq,substitute]
    exact ih a.1 g r l s p i _ hi
  | @gen n Γ b t _ hb =>
    intro i c hi
    have e : act (fun j => val (.gen b) ξ (ρ j)) (diag (codes.get i)) =
        fun j => val b (push (codes.get i) ξ) (ρ j) := by
      funext j; exact eval (finVal _ (change ξ) (fixed (ρ j))) (codes.valid i)
    rw [e]
    apply hb (k := k+1) a (g.pushD (codes.valid i)) r
    · intro j
      cases j with
      | zero => exact ⟨i,hi,rfl⟩
      | succ j => exact l j
    · intro j hj
      cases j with
      | zero => omega
      | succ j => exact s j (Nat.le_of_succ_le_succ hj)
    · intro j a hj
      rw [List.getElem?_map] at hj
      obtain ⟨b,hb',rfl⟩ := Option.map_eq_some_iff.mp hj
      rw [weaken]; exact p j b hb'

end F17.Instances
