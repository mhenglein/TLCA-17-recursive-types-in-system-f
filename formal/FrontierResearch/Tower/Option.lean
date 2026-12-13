import FrontierResearch.Tower.Rank

/-! The positive operator G, including its action on arrows. -/
namespace F17.Tower.Option
open Tm F17.Stream F17.Scott

def mapG := gen (gen (lam (.arr (.var 1) (.var 0)) (lam (G (.var 1))
  (gen (lam (.var 0) (lam (.arr (.var 1) (.var 0))
    (app (app (inst (var 2) (.var 0)) (var 1))
      (lam (.var 2) (app (var 1) (app (var 4) (var 0)))))))))))

def schemeG (a b : Ty) := Ty.arr (.arr a b) (.arr (G a) (G b))

theorem poly : Has 0 [] mapG (.all (.all (schemeG (.var 1) (.var 0)))) := by
  have a : Ty.ok 2 (.var 1) := Nat.lt_succ_self _
  have b : Ty.ok 2 (.var 0) := Nat.zero_lt_succ _
  have y : Ty.ok 3 (.var 0) := Nat.zero_lt_succ _
  apply Has.gen
  apply Has.gen
  apply Has.lam (show Ty.ok 2 (.arr (.var 1) (.var 0)) from ⟨a,b⟩)
  apply Has.lam (goodG a)
  apply Has.gen
  apply Has.lam y
  apply Has.lam (show Ty.ok 3 (.arr (.var 1) (.var 0)) from ⟨show 1 < 3 by decide,y⟩)
  apply Has.app (a := .arr (.var 2) (.var 0))
  · apply Has.app (a := .var 0)
    · rw [← instanceG (.var 2) (.var 0)]
      exact .inst (.var rfl) y
    · exact .var rfl
  exact .lam (show 2 < 3 by decide) (.app (a := .var 1) (.var rfl)
    (.app (a := .var 2) (.var rfl) (.var rfl)))

theorem typed {n a b} (u : Ty.ok n a) (v : Ty.ok n b) :
    Has n [] (inst (inst mapG a) b) (schemeG a b) := by
  have h (k) : Has k [] mapG (.all (.all (schemeG (.var 1) (.var 0)))) := by
    induction k with
    | zero => exact poly
    | succ _ ih => exact more ih
  have i := Has.inst (h n) u
  simp [schemeG,G,Scott.body,Ty.put,Ty.liftAt] at i
  have j := Has.inst i v
  simpa [schemeG,G,Scott.body,Ty.put,Ty.liftAt,Ty.liftLift] using j

theorem replacement (a) : Ty.put 0 a (G (.var 0)) = G a := by
  simp [G,Scott.body,Ty.liftAt,Ty.put]

theorem image {a b f} (u : Ty.ok 0 a) (v : Ty.ok 0 b) (p : Has 0 [] f (.arr a b)) (x) :
    Conv (app (lift mapG a b f) x)
      (gen (lam (.var 0) (lam (.arr b (.var 0))
        (app (app (inst (((x.liftTy 0).liftAt 0).liftAt 0) (.var 0)) (var 1))
          (lam a (app (var 1) (app f (var 0)))))))) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.betaTy _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Ty.put,liftClosed u,liftClosed v,
    putClosed (larger u),(typeFree p).1,still p,subst p]
  exact .refl

theorem identity {a} (u : Ty.ok 0 a) (x) :
    Conv (app (lift mapG a a (unitFn a)) x) x := by
  apply Conv.trans (image u u (idHas u) x)
  apply Conv.trans _ (Conv.etaTy x)
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (.var 0) (inst (x.liftTy 0) (.var 0)))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta (.arr a (.var 0))
    (app (inst ((x.liftTy 0).liftAt 0) (.var 0)) (var 0)))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.eta a (var 0))
  exact .lam _ (.app .refl (Conv.beta _ _ _))

theorem onVar {a b c f g} (u : Ty.ok 0 a) (v : Ty.ok 0 b) (w : Ty.ok 0 c)
    (p : Has 0 [] f (.arr a b)) (q : Has 0 [] g (.arr b c)) :
    Conv (app (lift mapG b c g) (app (lift mapG a b f) (var 0)))
      (app (lift mapG a c (comp a g f)) (var 0)) := by
  apply Conv.trans (Conv.app .refl (image u v p _))
  apply Conv.trans (image v w q _)
  apply Conv.trans _ (image u w (compTyped u q p) _).symm
  apply Conv.gen
  apply Conv.lam
  apply Conv.lam
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Tm.liftTy,Tm.liftAt,Ty.liftAt,Ty.put,
    (typeFree (more p)).1,(typeFree p).2,still p,subst p,still q,liftClosed (larger u),
    putClosed u]
  apply Conv.app .refl
  apply Conv.lam
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst q]
  exact .app .refl (compApply q.bound p.bound _).symm

theorem compose {a b c f g} (u : Ty.ok 0 a) (v : Ty.ok 0 b) (w : Ty.ok 0 c)
    (p : Has 0 [] f (.arr a b)) (q : Has 0 [] g (.arr b c)) (x) :
    Conv (app (lift mapG b c g) (app (lift mapG a b f) x))
      (app (lift mapG a c (comp a g f)) x) := by
  have h := Conv.replace (onVar u v w p q) (G a) x
  have m {a b f} (i : Ty.ok 0 a) (j : Ty.ok 0 b) (k : Has 0 [] f (.arr a b)) :
      Has 0 [] (lift mapG a b f) (.arr (G a) (G b)) := .app (typed i j) k
  simpa [Tm.put,subst (m u v p),subst (m v w q),subst (m u w (compTyped u q p))] using h

def action : Action where
  obj := G
  term := mapG
  good := goodG
  replace := replacement
  closed := ⟨_,poly⟩
  typed := typed
  identity := identity
  compose := compose

theorem noScottRank (r : Ty → Nat) (h : MonotoneRank r) :
    ¬ ∀ a, Ty.ok 0 a → r a < r (G a) := noRank action r h

end F17.Tower.Option
