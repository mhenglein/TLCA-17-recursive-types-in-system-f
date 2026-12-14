import FrontierResearch.HiddenRefinement.Policy

namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Diagonal (legal Assign fill filledClosed packed envEq)
open Layered (Named Good)

def choices (W : Policy) (τ : Assign) (ζ : Env) (σ π δ : Assignment) :=
  ∀ j, ∃ i t, ζ j = codes.get i ∧ name t = π j ∧ W (τ j) i t (δ j) (σ j)

theorem assign {W τ ζ σ π δ} (ok : free W) (u : choices W τ ζ σ π δ)
    (v : Named π) (a : Ty) :
    ∃ i d, Tags.tag a ζ = codes.get i ∧ name d = lowCan a π ∧
      W (fill τ a 0) i d (Layered.Refine.pred 1 a π δ) (pred W a σ π δ) := by
  cases a with
  | var j =>
    obtain ⟨i,t,e,f,b⟩ := u j
    refine ⟨i,t,e,f,?_⟩
    simp only [fill,Nat.not_lt_zero,if_false,Nat.sub_zero]
    exact b
  | arr a b =>
    obtain ⟨d,h⟩ := Layered.describe v (.arr a b)
    exact ⟨0,d,rfl,h,ok.1 _ _ _ _⟩
  | all b =>
    obtain ⟨d,h⟩ := Layered.describe v (.all b)
    exact ⟨0,d,rfl,h,ok.1 _ _ _ _⟩

def matchesUpper (W σ π δ) (Γ : List Ty) (ρ : Env) :=
  ∀ i a, Γ[i]? = some a → holds W a σ π δ (ρ i)

theorem typing {W} (ok : free W) {k Γ m t} (p : Has k Γ m t)
    {τ ζ σ π δ ρ s} (l : legal τ) (u : choices W τ ζ σ π δ)
    (v : Named π) (y : Valid ρ) (z : Good π Γ ζ s)
    (upper : matchesUpper W σ π δ Γ ρ) (refined : Layered.Refine.Matches 1 π δ Γ s) :
    holds W t σ π δ (val m (coded τ) ζ ρ s) := by
  induction p generalizing τ ζ σ π δ ρ s with
  | var e => exact upper _ _ e
  | @app n _ _ _ _ _ _ hx a b =>
    have yes : Layered.Refine.Compatible 1 n ζ π δ := by
      intro j _
      obtain ⟨i,t,e,f,h⟩ := u j
      exact ⟨i,e,fun eq => f.symm.trans (ok.2 _ _ _ _ (eq ▸ h))⟩
    exact a l u v y z upper refined _ (Tags.closedVal _ z.g z.r) (z.get _ _ _ hx)
      (Layered.Refine.typing hx z yes refined) _ (Layered.closed _ (valid τ) z.g y z.r)
      (b l u v y z upper refined)
  | lam _ _ a =>
    intro x cx px fx w cw pw
    rw [Layered.lam _ _ _ _ _ _ cx cw]
    apply a l u v (y.pushD cw) (z.tm _ cx px)
    · rintro (_|j) t e
      · simp at e; subst t; exact pw
      exact upper j t e
    · rintro (_|j) t e
      · simp at e; subst t; exact fx
      exact refined j t e
  | @inst k Γ f a b e _ ih =>
    obtain ⟨i,d,tagEq,canEq,perm⟩ := assign ok u v a
    rw [val,packed l,substitute,tagEq,← canEq]
    exact ih l u v y z upper refined _ (filledClosed l _ _) _ _ _ _ perm
  | gen _ ih =>
    intro t ot i d C q w
    rw [Layered.gen _ _ _ _ _ (codes.valid i) (show Closed (code t) from cp _),envEq]
    apply ih _ _ (v.cons d) y (z.ty i d)
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [weaken]; exact upper j b x
    · intro j a e
      rw [List.getElem?_map] at e
      obtain ⟨b,x,rfl⟩ := Option.map_eq_some_iff.mp e
      rw [Layered.Refine.weaken]; exact refined j b x
    · rintro (_|j)
      · exact ot
      exact l j
    · rintro (_|j)
      · exact ⟨i,d,rfl,rfl,w⟩
      exact u j


open Stream.Raw (empty)
open Layered (ce)

def tests (W t) := holds W t initial seed seed

def termAt (m : Tm) (w : D) :=
  val m (coded (base N)) empty (push w empty) (push bot empty)

def lift (m : Tm) (w : D) := run (termAt m w) bot w

theorem topEnv : Good seed [] empty (push bot empty) :=
  ⟨ce,ce.pushD cb,fun _ => ⟨0,trivial,rfl⟩,by intro i a h; simp at h⟩
theorem validTerm (m) {w} (h : Closed w) : Closed (termAt m w) :=
  Layered.closed m (valid _) ce (ce.pushD h) (ce.pushD cb)
theorem validLift (m) {w} (h : Closed w) : Closed (lift m w) :=
  closedAp (closedAp (validTerm m h) _) _

theorem termTest {m t w W} (p : Has 0 [] m t) (h : Closed w) (f : free W) :
    tests W t (termAt m w) :=
  typing f p (Diagonal.legalBase _) (fun _ => ⟨0,.var 0,rfl,rfl,f.1 _ _ _ _⟩)
    .nil (ce.pushD h) topEnv (by intro i a b; simp at b) (by intro i a b; simp at b)

theorem passes {m t u w W} (p : Has 0 [] m (.arr t u)) (h : Closed w) (f : free W)
    (g : tests W t w) : tests W u (lift m w) :=
  termTest p h f _ cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _) _ h g

theorem reflect {e d t u w W} (p : Embeds 0 t u e d) (h : Closed w) (f : free W)
    (g : tests W u (lift e w)) : tests W t w := by
  let s := push bot empty
  let x := ap (Tags.val e empty s) bot
  have cx : Closed x := closedAp (Tags.closedVal _ ce (ce.pushD cb)) _
  have px : low u seed x := topEnv.get _ _ _ p.code bot cb (Tags.basic _ _ _ _)
  have rx : refineAt u seed seed x :=
    Layered.Refine.typing p.code topEnv (by intro i l; omega)
      (by intro i a b; simp at b) bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _)
  have k := termTest p.decode h f x cx px rx _ (validLift e h) g
  have eq : run (termAt d w) x (lift e w) = w :=
    Layered.sound p.left (valid (base N)) ce (ce.pushD h) (ce.pushD cb)
  exact eq ▸ k

theorem equivalence {e d t u w W} (p : Embeds 0 t u e d) (h : Closed w) (f : free W) :
    tests W u (lift e w) ↔ tests W t w := ⟨reflect p h f,passes p.code h f⟩

end F17.HiddenRefinement
