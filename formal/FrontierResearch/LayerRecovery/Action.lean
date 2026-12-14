import FrontierResearch.CarrierAmplification.Full
import FrontierResearch.Tower.Rank

/-! The action on the positive body H uses composition in the
handler's first map only. -/
namespace F17.LayerRecovery
open Tm F17.Stream Tower
open FiniteSpecialisation.Relative (T a)
open FiniteSpecialisation.Check (sound)

def adapt := gen (lam (.arr a (.var 3)) (lam (.arr a (.var 1)) (lam (P a)
  (app (app (app (inst (var 3) a)
    (lam a (app (var 6) (app (var 3) (var 0))))) (var 1)) (var 0)))))

def mapH := gen (gen (lam (.arr (.var 1) a) (lam (T (.var 1))
  (gen (lam (RAlg (.var 1) a) (app (inst (var 1) a) adapt))))))

def scheme (x y : Ty) := Ty.arr (.arr x y) (.arr (T x) (T y))

theorem poly : Has 0 [] mapH (.all (.all (scheme (.var 1) a))) := sound rfl

theorem typed {n x y} (u : Ty.ok n x) (v : Ty.ok n y) :
    Has n [] (inst (inst mapH x) y) (scheme x y) := by
  have h (k) : Has k [] mapH (.all (.all (scheme (.var 1) a))) := by
    induction k with
    | zero => exact poly
    | succ _ ih => exact more ih
  have i := Has.inst (h n) u
  simp [scheme,T,RAlg,P,a,Ty.put,Ty.liftAt] at i
  have j := Has.inst i v
  simpa [scheme,T,RAlg,P,a,Ty.put,Ty.liftAt,Ty.liftLift,Algebra.lift_lift _ (Nat.zero_le 1)] using j

theorem good {n x} (h : Ty.ok n x) : Ty.ok n (T x) := by
  have b := Ty.up (Ty.up h 0) 0
  simp [T,RAlg,P,a,Ty.ok,Ty.liftAt,b]

theorem replacement (x) : Ty.put 0 x (T a) = T x := by
  simp [T,RAlg,P,a,Ty.liftAt,Ty.put]

def step (x : Ty) (f : Tm) :=
  gen (lam (.arr a x) (lam (.arr a (.var 1)) (lam (P a)
    (app (app (app (inst (var 3) a)
      (lam a (app f (app (var 3) (var 0))))) (var 1)) (var 0)))))

def form (x y : Ty) (f t : Tm) :=
  gen (lam (RAlg y a) (app (inst ((t.liftTy 0).liftAt 0) a) (step x f)))

theorem image {x y f} (u : Ty.ok 0 x) (v : Ty.ok 0 y) (p : Has 0 [] f (.arr x y)) (t) :
    Conv (app (lift mapH x y f) t) (form x y f t) := by
  apply Conv.trans (Conv.app (Conv.app (Conv.inst _ (Conv.betaTy _ _)) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [form,step,adapt,RAlg,P,a,Tm.put,Tm.putTy,Ty.put,Ty.liftAt,liftClosed u,liftClosed v,
    putClosed (larger (larger u)),(typeFree p).1,still p,subst p]
  exact .refl

theorem identity {x} (u : Ty.ok 0 x) (t) :
    Conv (app (lift mapH x x (unitFn x)) t) t := by
  apply Conv.trans (image u u (idHas u) t)
  apply Conv.trans _ (Conv.etaTy t)
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (RAlg x a) (inst (t.liftTy 0) a))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (CarrierAmplification.Full.cancel (.arr a x) (.arr a (.var 1)) (P a))
  exact .gen (.lam _ (.lam _ (.lam _ (.app (.app (.app .refl
    (.lam _ (.beta _ _ _))) .refl) .refl))))

theorem onVar {x y z f g} (u : Ty.ok 0 x) (v : Ty.ok 0 y) (w : Ty.ok 0 z)
    (p : Has 0 [] f (.arr x y)) (q : Has 0 [] g (.arr y z)) :
    Conv (app (lift mapH y z g) (app (lift mapH x y f) (var 0)))
      (app (lift mapH x z (comp x g f)) (var 0)) := by
  apply Conv.trans (Conv.app .refl (image u v p _))
  apply Conv.trans (image v w q _)
  apply Conv.trans _ (image u w (compTyped u q p) _).symm
  apply Conv.gen
  apply Conv.lam
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [step,Tm.put,Tm.putTy,Tm.liftTy,Tm.liftAt,Ty.liftAt,Ty.put,a,P,
    (typeFree (more (more p))).1,(typeFree (more p)).2,still p,subst p,still q,
    (typeFree (more q)).1, liftClosed (larger (larger u)),putClosed (larger u),liftClosed (larger v)]
  apply Conv.app .refl
  apply Conv.gen
  apply Conv.lam
  apply Conv.lam
  apply Conv.lam
  apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,Tm.putTy,Tm.liftAt,Ty.put,(typeFree q).2,subst q,still p]
  apply Conv.app _ .refl
  apply Conv.app _ .refl
  apply Conv.app .refl
  apply Conv.lam
  apply Conv.trans (Conv.app .refl (Conv.beta _ _ _))
  simp [Tm.put,subst p]
  exact (compApply q.bound p.bound _).symm

theorem compose {x y z f g} (u : Ty.ok 0 x) (v : Ty.ok 0 y) (w : Ty.ok 0 z)
    (p : Has 0 [] f (.arr x y)) (q : Has 0 [] g (.arr y z)) (t) :
    Conv (app (lift mapH y z g) (app (lift mapH x y f) t))
      (app (lift mapH x z (comp x g f)) t) := by
  have h := Conv.replace (onVar u v w p q) (T x) t
  have m {x y f} (i : Ty.ok 0 x) (j : Ty.ok 0 y) (k : Has 0 [] f (.arr x y)) :
      Has 0 [] (lift mapH x y f) (.arr (T x) (T y)) := .app (typed i j) k
  simpa [Tm.put,subst (m u v p),subst (m v w q),subst (m u w (compTyped u q p))] using h

def action : Action where
  obj := T
  term := mapH
  good := good
  replace := replacement
  closed := ⟨_,poly⟩
  typed := typed
  identity := identity
  compose := compose

end F17.LayerRecovery
