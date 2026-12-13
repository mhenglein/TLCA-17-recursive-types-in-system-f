import FrontierResearch.Mendler
import FrontierResearch.Erase
import FrontierResearch.Model

namespace F17.BooleanPairing
open Tm

def B : Ty := .all (.arr (.var 0) (.arr (.var 0) (.var 0)))
def F (t : Ty) := Ty.arr B t
def alg (t y : Ty) := Ty.all (.arr (.arr (.var 0) (t.liftAt 0))
  (.arr (.arr (.var 0) (y.liftAt 0)) (.arr (F (.var 0)) (y.liftAt 0))))
def body (t : Ty) := Ty.arr (alg (t.liftAt 0) (.var 0)) (.arr (t.liftAt 0) (.var 0))
def step (t : Ty) := gen (lam (.arr (.var 0) (t.liftAt 0))
  (lam (.arr (.var 0) ((F t).liftAt 0)) (lam (F (.var 0))
    (lam B (app (var 3) (app (var 1) (var 0)))))))
def decoder (t : Ty) (r : Tm) := app (inst r (F t)) (step t)

theorem okB {n} : Ty.ok n B :=
  ⟨Nat.zero_lt_succ n, Nat.zero_lt_succ n, Nat.zero_lt_succ n⟩

theorem typed {n t} (h : Ty.ok n t) : Has n [] (step t) (alg t (F t)) :=
  .gen (.lam ⟨Nat.zero_lt_succ n, Ty.up h 0⟩
    (.lam ⟨Nat.zero_lt_succ n, Ty.up (t := F t) ⟨okB,h⟩ 0⟩
      (.lam ⟨okB,Nat.zero_lt_succ n⟩ (.lam okB
        (.app (a := .var 0) (.var rfl) (.app (a := B) (.var rfl) (.var rfl)))))))

/-- Instance at result F(t), step above, input variable 0. -/
def equation (t : Ty) (c r : Tm) :=
  Conv (app (decoder t r) (app c (var 0)))
    (app (app (app (inst (step t) t) (inst ident t)) (decoder t r)) (var 0))

theorem reader {n t c r} (h : Ty.ok n t) (hc : Has n [] c (.arr (F t) t))
    (hr : Has n [] r (.all (body t))) (law : equation t c r) :
    Embeds n (F t) t c (decoder t r) := by
  have w : Ty.ok n (F t) := ⟨okB,h⟩
  have a := Has.inst hr w
  have e : Ty.put 0 (F t) (body t) = .arr (alg t (F t)) (.arr t (F t)) := by
    simp [body,alg,Ty.put,Ty.liftAt,Ty.cancel,Ty.liftLift]
    <;> rfl
  rw [e] at a
  refine ⟨w,h,hc,.app a (typed h),?_⟩
  apply Conv.trans law
  unfold step
  apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.lam _ (Conv.app (Conv.betaTy _ _) .refl))
  apply Conv.trans (Conv.lam _ (Conv.beta _ _ _))
  exact Conv.eta B (var 0)

def bit (i : Nat) := gen (lam (.var 0) (lam (.var 0) (var i)))
def choose (t : Ty) (b x y : Tm) := app (app (inst b t) x) y
def pairArg (t : Ty) := lam B (choose t (var 0) (var 2) (var 1))
def pack (t : Ty) (c : Tm) := app c (pairArg t)

theorem packTyped {n t c} (h : Ty.ok n t) (hc : Has n [] c (.arr (F t) t)) :
    Has n [t,t] (pack t c) t :=
  .app (hc.append [t,t]) (.lam okB (.app (a := t) (.app (a := t)
    (.inst (b := .arr (.var 0) (.arr (.var 0) (.var 0))) (.var rfl) h)
    (.var rfl)) (.var rfl)))

theorem select {n t c d} (h : Embeds n (F t) t c d) (b : Tm) :
    Conv (app (app d (pack t c)) b) (choose t b (var 1) (var 0)) :=
  (Conv.app (h.atTerm _) .refl).trans (.beta _ _ _)

theorem projections {n t c d} (h : Embeds n (F t) t c d) :
    Conv (app (app d (pack t c)) (bit 1)) (var 1) ∧
    Conv (app (app d (pack t c)) (bit 0)) (var 0) := by
  constructor <;> apply Conv.trans (select h _) <;>
    apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) <;>
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl) <;> exact Conv.beta _ _ _

end F17.BooleanPairing
