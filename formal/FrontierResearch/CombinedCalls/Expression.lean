import FrontierResearch.CombinedCalls.Outside
import FrontierResearch.CombinedCalls.Control
import FrontierResearch.CombinedCalls.Later

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can)
open Diagonal (coded legal valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

def leaf (E : Ty) (u : Tm) : Tm := .app (.inst (.var 4) E) u

theorem callType {E u} (o : Ty.ok 4 E) (h : Has 4 ΓD u (H E)) : Has 4 ΓD (leaf E u) E :=
  .app (a := H E) (Has.inst (b := .arr (H a) a) (Has.var rfl) o) h

/-- Parse before contraction. Whole calls are leaves even if their
handlers contain further calls. -/
inductive Expr : Tm → Ty → Prop where
  | other {m t} : Has 4 ΓD m t → outside 4 m = true → Expr m t
  | child {E u} : Ty.ok 4 E → Has 4 ΓD u (H E) → Expr (leaf E u) E
  | use {x f t b} : Expr f (.arr t b) → Expr x t → Expr (.app f x) b

theorem Expr.typed {m t} (p : Expr m t) : Has 4 ΓD m t := by
  induction p with
  | other h _ => exact h
  | child o h => exact callType o h
  | use _ _ f x => exact .app f x

theorem original {m} (ht : Has 4 ΓD m (H a)) :
    Expr (Tm.app (.var 2) (leaf a m)) (.var 3) :=
  .use (.other (.var rfl) rfl)
    (.child (FiniteSpecialisation.Check.ok rfl) ht)

theorem two : Expr body (.var 3) := by
  refine .use (.use (.other twoCalls.1 rfl) ?_) ?_
  · unfold atD
    exact .child (FiniteSpecialisation.Check.ok rfl) (FiniteSpecialisation.Check.sound rfl)
  · unfold atZ
    exact .child (FiniteSpecialisation.Check.ok rfl) (FiniteSpecialisation.Check.sound rfl)

open Tm

def plain := appInput (var 10) (var 3) (var 9)
def combineD :=
  Tm.lam a (Tm.lam a (app (var 4) (app (app (var 2)
    (Tm.gen (Tm.lam a (var 2)))) (Tm.lam (FiniteSpecialisation.Joint.K a) (var 1)))))
def repeatD := app (app combineD atD) atD
def arrow := Ty.arr (.var 3) (.var 3)
def atArrow := leaf arrow (Tm.lam (Q arrow) (Tm.lam (.var 3) (var 0)))

theorem noCalls : Expr plain (.var 3) := .other (FiniteSpecialisation.Check.sound rfl) rfl

theorem repeated : Expr repeatD (.var 3) := by
  have q : Expr atD a :=
    .child (FiniteSpecialisation.Check.ok rfl) (FiniteSpecialisation.Check.sound rfl)
  exact .use (.use (.other (FiniteSpecialisation.Check.sound rfl) rfl) q) q

theorem compound : Expr (app atArrow plain) (.var 3) := by
  have q : Expr atArrow arrow := .child (FiniteSpecialisation.Check.ok rfl)
    (FiniteSpecialisation.Check.sound rfl)
  exact .use q noCalls

/-- A single interpretation must work at all the call leaves. -/
theorem assemble {t m τ ζ σ π δ ρ s R out} (p : Expr m t)
    (l : legal τ) (u : Rows.choices (Rows.policy R out) τ ζ σ π δ)
    (v : Named π) (ev : Eventually π δ) (y : Valid ρ) (g : Both π δ ΓD ζ s)
    (upper : ∀ i a, ΓD[i]? = some a → i ≠ 4 → Rows.holds (Rows.policy R out) a σ π δ (ρ i))
    (calls : ∀ E w, Ty.ok 4 E → Has 4 ΓD w (H E) →
      Rows.holds (Rows.policy R out) E σ π δ (val (leaf E w) (coded τ) ζ ρ s)) :
    Rows.holds (Rows.policy R out) t σ π δ (val m (coded τ) ζ ρ s) := by
  induction p with
  | other h k => exact outsideOK h k l u v ev y g upper
  | child o h => exact calls _ _ o h
  | use _ x f a =>
    exact f _ (Tags.closedVal _ g.left.g g.left.r) (g.left.get _ _ _ x.typed)
      (g.get _ _ _ x.typed) _ (closed _ (valid τ) g.left.g y g.left.r) a

end F17.Layered.CombinedCalls
