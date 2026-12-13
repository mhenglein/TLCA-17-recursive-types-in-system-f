import FrontierResearch.Rectangles.Sites

namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (val eval finVal change closedVal tag codes cb)

def policy (m us) := allow m (entries m us)

theorem validTests (m us) : Tests (policy m us) where
  low := ⟨by unfold three; decide,.inr (.stop _ _)⟩
  top := fun _ i => ⟨i,.inl (entriesOK m us).top⟩
  only := fun _ _ a => a.1
  zero := fun _ _ a => ⟨by unfold three; decide,a.2⟩

/-- A site can use an entry for its argument or the test at the
receiving binder. Only the latter can bypass table membership. -/
theorem instantiate {k a b m us ξ σ z} (s : fits k σ)
    (l : compatible (policy m us) ξ σ) (h : permits k a b m us)
    (f : holds (policy m us) (.all b) σ z) :
    holds (policy m us) (Ty.put 0 a b) σ (act z (diag (tag a ξ))) := by
  obtain ⟨i,wi,e⟩ := Tags.allowedTag (z := codes) (W := three)
    (by unfold three; decide) (fun j => by
      obtain ⟨v,r,t⟩ := l j
      exact ⟨v,r.1,t⟩) a
  rw [e,substitute]
  rcases h with ⟨j,rfl⟩|⟨v,p,r,rfl⟩|d
  · obtain ⟨_,w,_⟩ := l j
    exact f i (σ j) ⟨wi,w.2⟩
  · rw [outer s]
    exact f i _ ⟨wi,.inl (fixedEntry p r)⟩
  · have u : ∀ j, ready (σ j) := fun j => by
      obtain ⟨_,w,_⟩ := l j
      exact entry (entriesOK m us) w
    apply atReceiver d (complete (entriesOK m us) a u)
    exact fun q w => f i q (smallTest (entriesOK m us) wi w)

def respects (k : Nat) (Γ : List Ty) (e : Tm) (t : Ty) (m : Nat) (us : List Ty) :=
  ∀ (ξ : Env) (ρ : Slot → Env) (σ : Assignment),
    Valid ξ → (∀ j, Valid (ρ j)) → compatible (policy m us) ξ σ → fits k σ →
    matchesEnv (policy m us) σ Γ ρ →
    holds (policy m us) t σ (fun j => val e ξ (ρ j))

theorem typing {n Γ e t k} (h : Has n Γ e t) (a : ¬ bad k n Γ e) :
    Eventually (respects k Γ e t) := by
  induction h generalizing k with
  | var h =>
    exact ⟨0,[],fun _ _ _ _ _ _ _ _ _ _ _ p => p _ _ h⟩
  | app _ _ hf hx =>
    apply ((hf (k := k) (fun e => a (.inl e))).both (hx (k := k) (fun e => a (.inr e)))).map
    rintro m us ⟨f,x⟩ ξ ρ σ g r l s p
    exact f _ _ _ g r l s p _ (fun j => closedVal _ g (r j)) (x _ _ _ g r l s p)
  | @lam n Γ t u b _ _ hb =>
    apply (hb (k := k) a).map
    intro m us f ξ ρ σ g r l s p X hx q
    have e : act (fun j => val (.lam t b) ξ (ρ j)) X =
        fun j => val b ξ (push (X j) (ρ j)) := by
      funext j; exact eval (finVal _ (Tags.fixed ξ) (change (ρ j))) (hx j)
    rw [e]
    apply f _ _ _ g (fun j => (r j).pushD (hx j)) l s
    intro i t hi
    cases i with
    | zero => simp at hi; subst t; exact q
    | succ j => exact p j t hi
  | @inst n Γ f u b hf _ ih =>
    have site : supported k u b :=
      Classical.byContradiction (fun no => a (.inr ⟨b,hf,no⟩))
    apply ((ih (k := k) (fun e => a (.inl e))).both (collect site)).map
    rintro m us ⟨f',y⟩ ξ ρ σ g r l s p
    exact instantiate s l y (f' _ _ _ g r l s p)
  | @gen n Γ b t _ hb =>
    apply (hb (k := k+1) a).map
    intro m us f ξ ρ σ g r l s p i c hi
    have e : act (fun j => val (.gen b) ξ (ρ j)) (diag (codes.get i)) =
        fun j => val b (push (codes.get i) ξ) (ρ j) := by
      funext j; exact eval (finVal _ (change ξ) (Tags.fixed (ρ j))) (codes.valid i)
    rw [e]
    apply f _ _ _ (g.pushD (codes.valid i)) r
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

theorem checked {n e t} (h : Has n [] e t) (a : ¬ bad 0 n [] e) :
    Eventually (fun m us => Passes (policy m us) t e) := by
  apply (typing h a).map
  intro m us f x hx
  exact f _ _ _ (fun _ => cb) (fun j _ => hx j)
    (fun _ => ⟨0,(validTests m us).low,rfl⟩) (fun _ _ => rfl)
    (by intro i t v; simp at v)

end F17.Rectangles
