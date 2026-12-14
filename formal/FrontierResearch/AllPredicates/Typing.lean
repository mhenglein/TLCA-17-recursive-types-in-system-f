import FrontierResearch.AllPredicates.Rows

namespace F17.Layered.Rows
open Pure.Model
open Tags (Can Assignment codes allTags extendAt ap bot cb cp initial)
open Diagonal (legal Assign coded code fill filledClosed valid packed extend envEq)

structure Both (π : Assignment) (δ : Table) (Γ : List Ty) (ζ s : Env) : Prop where
  left : Good π Γ ζ s
  right : ∀ r, Good (δ r) Γ ζ s

namespace Both
variable {π δ Γ ζ s} (v : Both π δ Γ ζ s)
include v

theorem tm (a) {x} (c : Closed x) (p : low a π x) (q : test a δ x) :
    Both π δ (a :: Γ) ζ (push x s) :=
  ⟨v.left.tm a c p, fun r => (v.right r).tm a c (q r)⟩

theorem ty (i d c) : Both (add (name d) π) (more c δ) (Γ.map (Ty.liftAt 0))
    (push (codes.get i) ζ) s := by
  exact ⟨v.left.ty i d,fun r => (BottomChild.Both.ty ⟨v.left,v.right r⟩ i d (c r)).right⟩

theorem get (k t m) (h : Has k Γ m t) : test t δ (Tags.val m ζ s) :=
  fun r => (v.right r).get k t m h
end Both

def Eventually {α : Type} (x : α) (f : Row → α) :=
  ∃ b : Nat, ∀ r : Row, b ≤ r.1 → f r = x

theorem extend {π δ c e} (h : Eventually (π : Assignment) δ)
    (g : Eventually c (e : Column)) : Eventually (add c π) (more e δ) := by
  obtain ⟨a,p⟩ := h
  obtain ⟨b,q⟩ := g
  refine ⟨a+b,fun r k => ?_⟩
  change add (e r) (δ r) = _
  rw [p r (by omega),q r (by omega)]

def stable (W : Policy) := ∀ {t i d c q}, W t i d c q → Eventually (name d) c


def choices (W : Policy) (τ : Assign) (ζ : Env) (σ π : Assignment) (δ : Table) :=
  ∀ j, ∃ i t, ζ j = codes.get i ∧ name t = π j ∧ W (τ j) i t (fun r => δ r j) (σ j)

def ready (W : Policy) :=
  ∀ {τ : Assign} {σ π : Assignment} {δ : Table}, legal τ → Named π → Eventually π δ →
    ∀ a, (¬ ∃ j, a = Ty.var j) →
      ∃ d, name d = lowCan a π ∧ W (fill τ a 0) 0 d (interp a δ) (pred W a σ π δ)

theorem assign {W τ ζ σ π δ} (ok : ready W) (l : legal τ)
    (u : choices W τ ζ σ π δ) (v : Named π) (b : Eventually π δ) (a : Ty) :
    ∃ i d, Tags.tag a ζ = codes.get i ∧ name d = lowCan a π ∧
      W (fill τ a 0) i d (interp a δ) (pred W a σ π δ) := by
  by_cases k : ∃ j, a = Ty.var j
  · obtain ⟨j,rfl⟩ := k
    obtain ⟨i,t,e,f,b⟩ := u j
    refine ⟨i,t,e,f,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact b
  obtain ⟨d,h,g⟩ := ok (σ := σ) (δ := δ) l v b a k
  refine ⟨0,d,?_,h,g⟩
  cases a with
  | var j => exact False.elim (k ⟨j,rfl⟩)
  | _ => rfl

def matchesUpper (W σ π δ) (Γ : List Ty) (ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W a σ π δ (ρ i)

theorem typing {W} (st : stable W) (ok : ready W) {k Γ m t} (p : Has k Γ m t)
    {τ ζ σ π δ ρ s} (l : legal τ) (u : choices W τ ζ σ π δ)
    (v : Named π) (ev : Eventually π δ) (y : Valid ρ) (g : Both π δ Γ ζ s)
    (upper : matchesUpper W σ π δ Γ ρ) :
    holds W t σ π δ (val m (coded τ) ζ ρ s) := by
  induction p generalizing τ ζ σ π δ ρ s with
  | var e => exact upper _ _ e
  | app _ hx a b =>
    exact a l u v ev y g upper _ (Tags.closedVal _ g.left.g g.left.r)
      (g.left.get _ _ _ hx) (g.get _ _ _ hx)
      _ (closed _ (valid τ) g.left.g y g.left.r) (b l u v ev y g upper)
  | lam _ _ a =>
    intro x cx px qx z cz pz
    rw [lam _ _ _ _ _ _ cx cz]
    apply a l u v ev (y.pushD cz) (g.tm _ cx px qx)
    intro i t e
    cases i with
    | zero => simp at e; subst t; exact pz
    | succ j => exact upper _ _ e
  | @inst k Γ f a b e _ ih =>
    obtain ⟨i,d,tagEq,canEq,perm⟩ := assign ok l u v ev a
    rw [val,packed l,substitute,tagEq,← canEq]
    exact ih l u v ev y g upper _ (filledClosed l _ _) _ _ _ _ perm
  | gen _ ih =>
    intro t ot i d c q w
    rw [gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq]
    apply ih _ _ (v.cons d) (extend ev (st w)) y (g.ty i d c)
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [weaken]; exact upper j b x
    · intro j; cases j with
      | zero => exact ot
      | succ j => exact l j
    · intro j; cases j with
      | zero => exact ⟨i,d,rfl,rfl,w⟩
      | succ j => exact u j

end F17.Layered.Rows
