import FrontierResearch.Algebra.Typing
import FrontierResearch.MIterator.Limits

namespace F17.MIterator
open Pure.Model Square Fibre Instances Rectangles
open Tags (codes ap bot cb apBot closedAp)

open Tm

/-- The Mendler iterator for P. Its step receives exactly a recursive
call and the predecessor. There is no map from X to M. -/
def M := carrier (P (.var 0))
def alg := step (.var 0) (.arr (P (.var 0)) (.var 1))
def recFn := lam M (app (inst (var 0) (.var 0)) (var 1))
def iter := gen (lam alg recFn)
def wrap := lam (P M) (gen (lam alg (app (app (inst (var 0) M) recFn) (var 1))))
def use := app (inst iter (.var 0)) (var 1)

theorem okM (n) : M.ok n := by
  simp [M,carrier,body,step,stepBody,P,Ty.ok,Ty.liftAt]

theorem okAlg : alg.ok 1 := by
  simp [alg,step,stepBody,P,Ty.ok,Ty.liftAt]

theorem callTyped (Γ) : Has 1 (alg :: Γ) recFn (.arr M (.var 0)) := by
  have t : Has 1 (M :: alg :: Γ) (var 0) M := .var rfl
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  exact .lam (okM 1) (.app (.inst (b := body (P (.var 0))) t a) (.var rfl))

theorem iterTyped : Has 0 [] iter (.all (.arr alg (.arr M (.var 0)))) :=
  .gen (.lam okAlg (callTyped []))

theorem wrapTyped : Has 0 [] wrap (.arr (P M) M) := by
  have k : Has 1 [alg,P M] (var 0) alg := .var rfl
  have a : Has 1 [alg,P M] (inst (var 0) M)
      (.arr (.arr M (.var 0)) (.arr (P M) (.var 0))) :=
    .inst (b := stepBody (.var 0) (.arr (P (.var 0)) (.var 1))) k (okM 1)
  exact .lam (Pok (okM 0)) (.gen (.lam okAlg
    (.app (.app a (callTyped [P M])) (.var rfl))))

theorem sides :
    Has 1 [P M,alg] (app use (app wrap (var 0))) (.var 0) ∧
    Has 1 [P M,alg] (app (app (inst (var 1) M) use) (var 0)) (.var 0) := by
  have k : Has 1 [P M,alg] (var 1) alg := .var rfl
  have x : Has 1 [P M,alg] (var 0) (P M) := .var rfl
  have i : Has 1 [] iter (.all (.arr alg (.arr M (.var 0)))) :=
    Algebra.freshType iterTyped 0
  have u : Has 1 [P M,alg] use (.arr M (.var 0)) :=
    .app (.inst (b := .arr alg (.arr M (.var 0))) (a := .var 0)
      (i.append [P M,alg]) (Nat.zero_lt_succ _)) k
  have a : Has 1 [P M,alg] (inst (var 1) M)
      (.arr (.arr M (.var 0)) (.arr (P M) (.var 0))) :=
    .inst (b := stepBody (.var 0) (.arr (P (.var 0)) (.var 1))) k (okM 1)
  have w : Has 1 [] wrap (.arr (P M) M) := Algebra.freshType wrapTyped 0
  exact ⟨.app u (.app (w.append [P M,alg]) x),.app (.app a u) x⟩

/-- Open equation at A, k and p. Index 1 is k and index 0 is p. -/
theorem equation :
    Conv (app use (app wrap (var 0))) (app (app (inst (var 1) M) use) (var 0)) := by
  have r : Conv use (lam M (app (inst (var 0) (.var 0)) (var 2))) :=
    .trans (.app (.betaTy _ _) .refl) (.beta _ _ _)
  apply Conv.trans (.app r (.beta _ _ _))
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (.app (.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  exact .app (.app .refl r.symm) .refl

theorem noDecoder {n c d} : ¬ Embeds n (P M) M c d :=
  iterator (.poly (.var 0)) (by simp [sign,P,Ty.liftAt])

/-- Double negation uses X under two arrow domains. -/
def twice := Ty.arr (.arr (.var 0) (.var 1)) (.var 1)

theorem double {n c d} :
    ¬ Embeds n (P (carrier twice)) (carrier twice) c d :=
  iterator (.arr (.arr (.var 0) (.var 1)) (.var 1)) (by simp [twice,sign])

end F17.MIterator
