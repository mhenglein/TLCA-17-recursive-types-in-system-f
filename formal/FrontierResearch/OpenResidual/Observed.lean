import FrontierResearch.OpenResidual.Case
import FrontierResearch.Split

/-! Keep the recursive call, the input and the literal carrier instance.
The first map returns the child at one open result type L. -/
namespace F17.OpenResidual.Observed
open Tm

def Q (a : Ty) : Ty :=
  let b := Ty.var 0
  let d := a.liftAt 0
  .all (.arr (.arr b d) (.arr (.arr d b) d))

def step (a b : Ty) : Ty :=
  let x := Ty.var 0
  let d := a.liftAt 0
  .all (.arr (.arr x (b.liftAt 0)) (.arr (.arr x d) (.arr (P x) d)))

def H (a : Ty) : Ty :=
  let x := Ty.var 0
  let d := a.liftAt 0
  .all (.arr (.arr x d) (.arr (.arr x (Q d)) (.arr (P x) d)))

def T := Ty.all (.arr (H (.var 0)) (.var 0))
def view (l : Ty) := Ty.arr (H l) l
def pairTy (a b : Ty) := Ty.all (.arr (.arr (a.liftAt 0) (.arr (b.liftAt 0) (.var 0))) (.var 0))
def W (y l : Ty) := pairTy y (view l)

def call (h : Tm) (x : Ty) (u v p : Tm) := app (app (app (inst h x) u) v) p
def move (a b : Ty) (f g q : Tm) : Tm :=
  -- source A, target B, f:A→B, g:B→A
  let d := b.liftAt 0
  let up := fun (t : Tm) => (((t.liftTy 0).liftAt 0).liftAt 0)
  gen (lam (.arr (.var 0) d) (lam (.arr d (.var 0))
    (app (up f) (app (app (inst (up q) (.var 0))
      (lam (.var 0) (app ((up g).liftAt 0) (app (var 2) (var 0)))))
      (lam (a.liftAt 0) (app (var 1) (app ((up f).liftAt 0) (var 0))))))))

-- Under X and p,v,u,g,f,x,h,p₀. Here g:A→B and f:B→A.
def pre := gen (lam (.arr (.var 0) (.var 1)) (lam (.arr (.var 0) (Q (.var 1)))
  (lam (P (.var 0)) (app (var 3) (call (var 6) (.var 0)
    (lam (.var 0) (app (var 5) (app (var 3) (var 0))))
    (lam (.var 0) (move (.var 1) (.var 2) (.var 5) (.var 4) (app (var 2) (var 0))))
    (var 0))))))

def C := lam (P T) (gen (lam (H (.var 0)) (call (var 0) T
  (lam T (app (inst (var 0) (.var 0)) (var 1)))
  (lam T (gen (lam (.arr (.var 0) (.var 1)) (lam (.arr (.var 1) (.var 0))
    (app (var 1) (app (inst (var 2) (.var 0)) pre))))))
  (var 1))))

def pair (a b : Ty) (x z : Tm) :=
  let up := fun t : Tm => (t.liftTy 0).liftAt 0
  gen (lam (.arr (a.liftAt 0) (.arr (b.liftAt 0) (.var 0))) (app (app (var 0) (up x)) (up z)))

-- X,L,Y are type indices 0,1,2 throughout the handler.
def X := Ty.var 0
def L := Ty.var 1
def Y := Ty.var 2
def w := W Y L
def left (t : Tm) := app (inst t Y) (lam Y (lam (view L) (var 1)))
def right (k : Tm) := lam w (app (app (inst (var 0) (view L)) (lam Y (lam (view L) (var 0))))
  (k.liftAt 0))
def fill (t : Tm) := lam L (pair Y (view L) (left (t.liftAt 0)) (lam (H L) (var 1)))

-- k,x,p,v,u,g in the first field. In the second, x,k,p,v,u,g under λx.
def firstMap := lam X (lam (H L)
  (app (right (var 0)) (app (app (inst (app (var 3) (var 1)) L)
    (fill (app (var 4) (var 1)))) (right (var 0)))))

def secondField := lam (H L) (call (var 0) X
  (lam X (app (right (var 1)) (app (var 4) (var 0))))
  (lam X (move w L (right (var 1)) (fill (app (var 4) (var 0))) (app (var 3) (var 0))))
  (var 1))

-- p,v,u,g in the body. No reference to the data argument.
def handler := gen (lam (.arr X w) (lam (.arr X (Q w)) (lam (P X)
  (pair Y (view L)
    (call (var 3) X firstMap (lam X (left (app (var 3) (var 0)))) (var 0))
    secondField))))

def alg := step (.var 1) (view (.var 0))
def run (g : Tm) := app (lam alg (lam T
  (app (inst (app (inst (var 0) (W (.var 1) (.var 0))) (handler.liftAt 0)) (.var 1))
    (lam (.var 1) (lam (view (.var 0)) (var 1)))))) g
def R := gen (gen (lam alg (run (var 0))))
def rTy := Ty.all (.all (.arr alg (.arr T (.var 1))))

set_option maxRecDepth 4096
set_option maxHeartbeats 900000
theorem cTyped : Has 0 [] C (.arr (P T) T) := Check.sound rfl
theorem rTyped : Has 0 [] R rTy := Check.sound rfl

-- Open contexts [p,g] and [L,Y].
def fold := app (inst (inst R (.var 1)) (.var 0)) (var 1)
def lhs := app fold (app C (var 0))
def read := lam T (lam (H (.var 0)) (app (inst (var 1) (.var 0)) (var 0)))
def rhs := call (var 1) T read fold (var 0)
def ctx := [P T,alg]
theorem leftTyped : Has 2 ctx lhs (.var 1) := Check.sound rfl
theorem rightTyped : Has 2 ctx rhs (.var 1) := Check.sound rfl

-- Expand k[X] u v p and the two functions passed to (v z)[B].
def qLong := gen (lam (.arr (.var 0) (.var 2)) (lam (.arr (.var 2) (.var 0))
  (app (app (inst (app (var 4) (var 2)) (.var 0))
    (lam (.var 0) (app (var 2) (var 0)))) (lam (.var 2) (app (var 1) (var 0))))))
def kLong := gen (lam (.arr X L) (lam (.arr X (Q L)) (lam (P X)
  (call (var 3) X (lam X (app (var 3) (var 0))) (lam X qLong) (var 0)))))
def readLong := lam T (lam (H (.var 0)) (app (inst (var 1) (.var 0)) kLong))

theorem shrinkQ : Conv qLong (app (var 2) (var 0)) := by
  let a := Ty.arr (.var 0) (.var 2)
  let b := Ty.arr (.var 2) (.var 0)
  let q := inst (app (var 2) (var 0)) (.var 0)
  have e : Conv qLong (gen (lam a (lam b
      (app (app (inst (app (var 4) (var 2)) (.var 0)) (var 1)) (var 0))))) :=
    .gen (.lam a (.lam b (.app (.app .refl (.eta (.var 0) (var 1))) (.eta (.var 2) (var 0)))))
  exact e.trans (.trans (.gen (.lam a (.eta b (app (q.liftAt 0) (var 0)))))
    (.trans (.gen (.eta a q)) (.etaTy (app (var 2) (var 0)))))

theorem shrinkK : Conv kLong (var 0) := by
  let a := Ty.arr X L
  let b := Ty.arr X (Q L)
  let k := inst (var 0) X
  have v : Conv (lam X qLong) (var 1) :=
    .trans (.lam X shrinkQ) (.eta X (var 1))
  have e : Conv kLong (gen (lam a (lam b (lam (P X)
      (call (var 3) X (var 2) (var 1) (var 0)))))) :=
    .gen (.lam a (.lam b (.lam (P X) (.app (.app (.app .refl (.eta X (var 2))) v) .refl))))
  exact e.trans (.trans (.gen (.lam a (.lam b
      (.eta (P X) (app (app (inst (var 2) X) (var 1)) (var 0))))))
    (.trans (.gen (.lam a (.eta b (app (inst (var 1) X) (var 0)))))
      (.trans (.gen (.eta a k)) (.etaTy (var 0)))))

def middle := call (var 1) T readLong fold (var 0)

set_option maxHeartbeats 1700000 in
theorem compute : Conv lhs rhs := by
  have h : Conv lhs middle :=
    (Check.norm 30 lhs).property.trans (Check.norm 30 middle).property.symm
  have j : Conv readLong read := .lam T (.lam _ (.app .refl shrinkK))
  exact h.trans (.app (.app (.app .refl j) .refl) .refl)

end F17.OpenResidual.Observed
