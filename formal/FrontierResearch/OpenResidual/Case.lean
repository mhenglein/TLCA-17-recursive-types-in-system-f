import FrontierResearch.SystemF

/-! Closed open-case programs for the two maps B → A and A → B.
The checker below produces proofs in Has and Conv. Fuel exhaustion
leaves the current term alone and cannot certify an extra equation. -/
namespace F17.OpenResidual
open Tm

def Q (a : Ty) : Ty :=
  let b := Ty.var 0
  let r := a.liftAt 0
  .all (.arr (.arr b r) (.arr (.arr r b) (.arr b r)))

def H (a : Ty) := Ty.arr (Q a) a
def N := Ty.all (.arr (H (.var 0)) (.var 0))
def Three := Ty.all (.arr (.var 0) (.arr (.var 0) (.arr (.var 0) (.var 0))))
def W (a : Ty) := Ty.arr Three a
def tag (i : Nat) := gen (lam (.var 0) (lam (.var 0) (lam (.var 0) (var (2-i)))))

-- ΛB. λf:B→A. λg:A→B. λb:B. ...
def pack (a : Ty) (t : Tm) : Tm :=
  gen (lam (.arr (.var 0) (a.liftAt 0))
    (lam (.arr (a.liftAt 0) (.var 0)) (lam (.var 0) t)))

def zero := gen (lam (H (.var 0)) (app (var 0) (pack (.var 0) (app (var 2) (var 0)))))

-- In the lifted package, c,v,u,q,b,g,f,h,... are numbered starting at zero.
def lifted := pack (.var 2) (app (var 6)
  (app (app (app (inst (var 3) (.var 0))
    (lam (.var 0) (app (var 6) (app (var 3) (var 0)))))
    (lam (.var 1) (app (var 2) (app (var 7) (var 0))))) (var 0)))

-- Under the outer package, then another package: b,g,f,b₀,g₀,f₀,h,n.
def body := pack (.var 1) (app (var 2)
  (app (inst (var 7) (.var 0))
    (lam (Q (.var 0)) (app (var 2) (app (var 7) lifted)))))

def succ := lam N (gen (lam (H (.var 0))
  (app (var 0) (pack (.var 0) (app (var 2) (app (var 1) (app (var 3) body)))))))

-- Inside the decoder handler, s,p,k,y are numbered starting at zero.
def route (i : Nat) :=
  app (app (app (app (inst (var 1) (.var 0))
    (lam (.var 0) (lam Three (var 1))))
    (lam (W (.var 0)) (app (var 0) (tag (i+1)))))
    (app (inst (var 3) (.var 0)) (var 2))) (tag i)

-- c,v,u,s,p,k,y inside the package returned to k.
def readBack := pack (.var 0)
  (app (app (app (app (inst (var 4) (.var 0))
    (lam (.var 0) (lam Three (app (var 4) (var 1)))))
    (lam (W (.var 1)) (app (var 2) (app (var 0) (tag 2))))) (var 0)) (tag 2))

def handler := lam (Q (W (.var 0))) (lam Three
  (app (app (app (inst (var 0) (.var 0)) (route 0)) (route 1)) (app (var 2) readBack)))

def pred := lam N (gen (lam (H (.var 0))
  (app (app (inst (var 1) (W (.var 0))) handler) (tag 0))))

-- ΛR.λc l y.y[R] (λp.p[R] id (λ_.l (pred y)) c).
def caseTy (r : Ty) := Ty.arr r (.arr (.arr N r) (.arr N r))
def choose := gen (lam (.var 0) (lam (.arr N (.var 0)) (lam N
  (app (inst (var 0) (.var 0)) (lam (Q (.var 0))
    (app (app (app (inst (var 0) (.var 0)) (lam (.var 0) (var 0)))
      (lam (.var 0) (app (var 3) (app pred (var 2))))) (var 3)))))))

namespace Check

def valid (n : Nat) (a : Ty) : Bool :=
  match a with
  | .var i => decide (i < n)
  | .arr s t => valid n s && valid n t
  | .all t => valid (n+1) t

theorem ok {n a} (e : valid n a = true) : a.ok n := by
  induction a generalizing n with
  | var i => exact of_decide_eq_true (p := i < n) e
  | arr a b u v =>
    simp only [valid, Bool.and_eq_true] at e
    exact ⟨u e.1, v e.2⟩
  | all t u => exact u e

def infer (n : Nat) (g : List Ty) : Tm → Option Ty
  | .var i => g[i]?
  | .lam a b => if valid n a then (infer n (a::g) b).map (.arr a) else none
  | .gen b => (infer (n+1) (g.map (Ty.liftAt 0)) b).map Ty.all
  | .app f x =>
    match infer n g f, infer n g x with
    | some (.arr a b), some c => if a = c then some b else none
    | _,_ => none
  | .inst f a =>
    match infer n g f with
    | some (.all b) => if valid n a then some (Ty.put 0 a b) else none
    | _ => none

theorem sound {n g t a} (e : infer n g t = some a) : Has n g t a := by
  induction t generalizing n g a with
  | var i => exact .var e
  | gen b u =>
    simp only [infer, Option.map_eq_some_iff] at e
    obtain ⟨_, h, rfl⟩ := e
    exact .gen (u h)
  | lam t b u =>
    rw [infer] at e
    split at e
    · rename_i ht
      obtain ⟨_, h, rfl⟩ := Option.map_eq_some_iff.mp e
      exact .lam (ok ht) (u h)
    · contradiction
  | app f x u v =>
    rw [infer] at e
    split at e
    · rename_i a' b c hf hx
      split at e
      · rename_i eq
        subst c
        cases e
        exact .app (u hf) (v hx)
      · contradiction
    · contradiction
  | inst f t u =>
    rw [infer] at e
    split at e
    · rename_i b h
      split at e
      · rename_i ht
        cases e
        exact .inst (u h) (ok ht)
      · contradiction
    · contradiction

end Check

theorem zeroTyped : Has 0 [] zero N := Check.sound rfl
theorem succTyped : Has 0 [] succ (.arr N N) := Check.sound rfl
theorem predTyped : Has 0 [] pred (.arr N N) := Check.sound rfl
theorem chooseTyped : Has 0 [] choose (.all (caseTy (.var 0))) := Check.sound rfl

end F17.OpenResidual

namespace F17.OpenResidual
open Tm
namespace Check

def weak : Nat → (t : Tm) → {u : Tm // Conv t u}
  | 0, t => ⟨t, .refl⟩
  | d+1, .app f x =>
    match weak d f with
    | ⟨.lam a b,h⟩ =>
      let v := weak d (Tm.put 0 x b)
      ⟨v.val, .trans (.app h .refl) (.trans (.beta a b x) v.property)⟩
    | ⟨u,h⟩ => ⟨.app u x, .app h .refl⟩
  | d+1, .inst f a =>
    match weak d f with
    | ⟨.gen b,h⟩ =>
      let v := weak d (Tm.putTy 0 a b)
      ⟨v.val, .trans (.inst a h) (.trans (.betaTy b a) v.property)⟩
    | ⟨u,h⟩ => ⟨.inst u a, .inst a h⟩
  | _+1, t => ⟨t, .refl⟩

def norm : Nat → (t : Tm) → {u : Tm // Conv t u}
  | 0, t => ⟨t, .refl⟩
  | d+1, t =>
    match weak 64 t with
    | ⟨.app f x,h⟩ =>
      let u := norm d f
      let v := norm d x
      ⟨.app u.val v.val, .trans h (.app u.property v.property)⟩
    | ⟨.inst f a,h⟩ =>
      let u := norm d f
      ⟨.inst u.val a, .trans h (.inst a u.property)⟩
    | ⟨.lam a t,h⟩ =>
      let u := norm d t
      ⟨.lam a u.val, .trans h (.lam a u.property)⟩
    | ⟨.gen t,h⟩ =>
      let u := norm d t
      ⟨.gen u.val, .trans h (.gen u.property)⟩
    | ⟨.var i,h⟩ => ⟨.var i,h⟩

end Check
end F17.OpenResidual

namespace F17.OpenResidual
open Tm
-- The normal form makes both uses of η explicit.
def expandedQ := pack (.var 0)
  (app (app (app (inst (var 3) (.var 0))
    (lam (.var 0) (app (var 3) (var 0))))
    (lam (.var 1) (app (var 2) (var 0)))) (var 0))
def expanded := gen (lam (H (.var 0))
  (app (inst (var 1) (.var 0)) (lam (Q (.var 0)) (app (var 1) expandedQ))))

theorem shrinkQ : Conv expandedQ (var 0) := by
  let b := Ty.var 0
  let a := Ty.var 1
  have m : Conv expandedQ (pack (.var 0)
      (app (app (app (inst (var 3) b) (var 2)) (var 1)) (var 0))) :=
    .gen (.lam (.arr b a) (.lam (.arr a b) (.lam b
      (.app (.app (.app .refl (.eta b (var 2))) (.eta a (var 1))) .refl))))
  exact m.trans (.trans
    (.gen (.lam (.arr b a) (.lam (.arr a b)
      (.eta b (app (app (inst (var 2) b) (var 1)) (var 0))))))
    (.trans (.gen (.lam (.arr b a)
      (.eta (.arr a b) (app (inst (var 1) b) (var 0)))))
      (.trans (.gen (.eta (.arr b a) (inst (var 0) b))) (.etaTy (var 0)))))

theorem shrink : Conv expanded (var 0) := by
  have k : Conv (lam (Q (.var 0)) (app (var 1) expandedQ)) (var 0) :=
    .trans (.lam _ (.app .refl shrinkQ)) (.eta _ (var 0))
  exact .trans (.gen (.lam _ (.app .refl k)))
    (.trans (.gen (.eta _ (inst (var 0) (.var 0)))) (.etaTy (var 0)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem predSucc : Conv (app pred (app succ (var 0))) (var 0) := by
  have h : Conv (app pred (app succ (var 0))) expanded :=
    (Check.norm 20 (app pred (app succ (var 0)))).property
  exact h.trans shrink

-- [n,l,c] in the term context and R in the type context.
def test (t : Tm) := app (app (app (inst choose (.var 0)) (var 2)) (var 1)) t

theorem first : Conv (test zero) (var 2) :=
  (Check.weak 32 (test zero)).property

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem next : Conv (test (app succ (var 0))) (app (var 1) (var 0)) := by
  have h : Conv (test (app succ (var 0))) (app (var 1) (app pred (app succ (var 0)))) :=
    (Check.weak 48 (test (app succ (var 0)))).property
  exact h.trans (.app .refl predSucc)

end F17.OpenResidual
