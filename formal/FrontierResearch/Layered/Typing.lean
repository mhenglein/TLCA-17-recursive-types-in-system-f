import FrontierResearch.Layered.Policy

namespace F17.Layered
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp initial)
open Diagonal (legal Assign coded code fill filledClosed valid packed extend envEq)

def choices (W : Policy) (τ : Assign) (ζ : Env) (σ π : Assignment) :=
  ∀ j, ∃ i t, ζ j = codes.get i ∧ name t = π j ∧ W (τ j) i t (σ j)

def ready (W : Policy) :=
  ∀ {τ : Assign} {σ π : Assignment}, legal τ → Named π →
    ∀ a, (¬ ∃ j, a = Ty.var j) →
      ∃ d, name d = lowCan a π ∧ W (fill τ a 0) 0 d (pred W a σ π)

theorem lower {W τ ζ σ π} (h : choices W τ ζ σ π) :
    Tags.Allowed codes allTags ζ := by
  intro j
  obtain ⟨i,_,e,_⟩ := h j
  exact ⟨i,trivial,e⟩

theorem assign {W τ ζ σ π} (ok : ready W) (l : legal τ)
    (u : choices W τ ζ σ π) (v : Named π) (a : Ty) :
    ∃ i d, Tags.tag a ζ = codes.get i ∧ name d = lowCan a π ∧
      W (fill τ a 0) i d (pred W a σ π) := by
  by_cases k : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := k
    obtain ⟨i,t,e,f,b⟩ := u j
    refine ⟨i,t,e,f,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact b
  obtain ⟨d,h,g⟩ := ok (σ := σ) l v a k
  refine ⟨0,d,?_,h,g⟩
  cases a with
  | var j => exact False.elim (k ⟨j,rfl⟩)
  | _ => rfl

def matchesUpper (W σ π) (Γ : List Ty) (ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W a σ π (ρ i)

theorem typing {W} (ok : ready W) {k Γ m t} (p : Has k Γ m t)
    {τ ζ σ π ρ s} (l : legal τ) (g : Valid ζ) (u : choices W τ ζ σ π)
    (v : Named π) (y : Valid ρ) (r : Valid s)
    (upper : matchesUpper W σ π Γ ρ) (botm : Tags.Matches codes allTags π Γ s) :
    holds W t σ π (val m (coded τ) ζ ρ s) := by
  induction p generalizing τ ζ σ π ρ s with
  | var e => exact upper _ _ e
  | app _ hx a b =>
    exact a l g u v y r upper botm _ (Tags.closedVal _ g r)
      (Tags.fundamental hx trivial g r (lower u) botm) _ (closed _ (valid τ) g y r)
      (b l g u v y r upper botm)
  | lam _ _ a =>
    intro x cx px z cz pz
    rw [lam _ _ _ _ _ _ cx cz]
    apply a l g u v (y.pushD cz) (r.pushD cx)
    · intro i t e
      cases i with
      | zero => simp at e; subst t; exact pz
      | succ j => exact upper _ _ e
    · intro i t e
      cases i with
      | zero => simp at e; subst t; exact px
      | succ j => exact botm _ _ e
  | @inst k Γ f a b e _ ih =>
    obtain ⟨i,d,tagEq,canEq,perm⟩ := assign ok l u v a
    rw [val,packed l,substitute,tagEq,← canEq]
    exact ih l g u v y r upper botm _ (filledClosed l _ _) _ _ _ perm
  | gen _ ih =>
    intro t ot i d q w
    rw [gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq]
    apply ih _ (g.pushD (codes.valid i)) _ (v.cons d) y r
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [weaken]; exact upper j b x
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [Tags.weaken]; exact botm j b x
    · intro j; cases j with
      | zero => exact ot
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact ⟨i,d,rfl,rfl,w⟩
      | succ j => exact u j

theorem fixed {t : Ty} (o : t.ok 0) (W σ π σ' π') :
    holds W t σ π = holds W t σ' π' := by
  have lo (a : Ty) : ∀ k, a.ok k → ∀ b c : Assignment, (∀ i, i < k → b i = c i) →
      low a b = low a c := by
    induction a with
    | var i => intro k p b c eq; simp only [low,Tags.holds,eq i p]
    | arr a b f g => intro k p u v eq; simp only [low,Tags.holds,f k p.1 _ _ eq,g k p.2 _ _ eq]
    | all b f =>
      intro k p u v eq
      have h (q) : low b (extendAt 0 q u) = low b (extendAt 0 q v) := by
        apply f _ p
        intro i m
        cases i with
        | zero => rfl
        | succ i => exact eq i (Nat.lt_of_succ_lt_succ m)
      simp only [low,Tags.holds,h]
  suffices e : ∀ a k, Ty.ok k a → ∀ b c d f : Assignment,
      (∀ i, i < k → b i = c i) → (∀ i, i < k → d i = f i) →
      holds W a b d = holds W a c f from
    e t 0 o σ σ' π π' (by intro i m; omega) (by intro i m; omega)
  intro a
  induction a with
  | var i => intro k p b c d f eq _; simp only [holds,eq i p]
  | arr a b g h =>
    intro k p u v x y eq en
    simp only [holds,g k p.1 _ _ _ _ eq en,h k p.2 _ _ _ _ eq en,lo a k p.1 _ _ en]
  | all b g =>
    intro k p u v x y eq en
    have sub (a b : Assignment) (h : ∀ i, i < k → a i = b i) (q) :
        ∀ i, i < k+1 → extendAt 0 q a i = extendAt 0 q b i := by
      intro i m
      cases i with
      | zero => rfl
      | succ i => exact h i (Nat.lt_of_succ_lt_succ m)
    simp only [holds,g _ p _ _ _ _ (sub _ _ eq _) (sub _ _ en _)]

end F17.Layered
