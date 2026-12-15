# Mark free uses through capture-free substitution

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import BaseB

/- Each *use* can see a different marked copy of a saved value.
   The argument-selection position is in the expanded syntax. -/
namespace Colour117
open F17 F17.CutSub R2Split Pure.Model17 F17.Tags17

abbrev Rows := Nat → Pure.Model17.Env

def readRows : Tm → Rows → D
  | .var i, r => r 0 i
  | .lam _ b, r => absD (fun x => readRows b (fun l => push x (r l)))
  | .app f x, r => ap (readRows f r) (readRows x (fun l => r (leaves f + l)))
  | .inst f _, r => readRows f r
  | .gen b, r => readRows b r

theorem rowSem (m : Tm) (g : Route) (a) (r : Env) :
    sem (F17.erase (number m g a)) r = readRows m (fun l i => r (g (a+l) i)) := by
  induction m generalizing g a r with
  | var => rfl
  | inst _ _ h | gen _ h => exact h _ _ _
  | lam t b h =>
    have e (x : D) : (fun l i => push x r (liftName (g (a+l)) i)) =
        fun l => push x (fun i => r (g (a+l) i)) := by
      funext l i; cases i <;> rfl
    funext t
    simp only [number,F17.erase,sem,h,e,readRows,absD]
  | app f u h w =>
    simp only [number,F17.erase,sem,h,w,readRows,Nat.add_assoc]
    rfl

theorem finiteR (m : Tm) (r : D → Rows) (f : ∀ l, Family (fun x => r x l)) :
    Fin (fun x => readRows m (r x)) := by
  induction m generalizing r with
  | var i => exact f 0 i
  | inst _ _ h | gen _ h => exact h r f
  | app m n h w =>
    exact finAp (h r f) (w (fun x i => r x (leaves m + i)) (fun i => f _))
  | lam t b h =>
    intro x a
    exact h (fun y l => push (hull (dom a)) (r y l)) (fun l => (f l).ext _) x (cod a)

theorem betaR (m : Tm) (r : Rows) {x : D} (hx : Closed x) :
    ap (absD (fun y => readRows m (fun l => push y (r l)))) x =
      readRows m (fun l => push x (r l)) :=
  eval (finiteR m (fun y l => push y (r l)) (fun _ => change _)) hx

theorem rowClosed (m : Tm) (r : Rows) (f : ∀ l, Valid (r l)) : Closed (readRows m r) := by
  induction m generalizing r with
  | var i => exact f 0 i
  | inst _ _ h | gen _ h => exact h r f
  | app m n h _ => exact closedAp (h r f) _
  | lam t b h =>
    exact closedAbs (finiteR b (fun y l => push y (r l)) (fun _ => change _))
      (fun y hy => h _ (fun l => (f l).pushD hy))

@[simp] theorem widthV (m : Tm) (k) : leaves (m.liftAt k) = leaves m := by
  induction m generalizing k <;> simp_all [Tm.liftAt, leaves]

@[simp] theorem widthT (m : Tm) (k) : leaves (m.liftTy k) = leaves m := by
  induction m generalizing k <;> simp_all [Tm.liftTy, leaves]

theorem readV (m : Tm) (r : Rows) (k x) :
    readRows (m.liftAt k) (fun l => insert k x (r l)) = readRows m r := by
  induction m generalizing k r with
  | var i =>
    by_cases g : i < k
    · simp [Tm.liftAt,readRows,Pure.Model17.insert,g]
    · simp [Tm.liftAt,readRows,Pure.Model17.insert,g,show ¬ i+1 < k by omega,show i+1 ≠ k by omega]
  | app m n h w =>
    simp only [Tm.liftAt,readRows,h,widthV,w (fun l => r (leaves m+l)) k]
  | lam a b h =>
    funext t
    simp only [Tm.liftAt,readRows,absD,← insert_next,h (fun l => push (hull (dom t)) (r l))]
  | inst _ _ h | gen _ h => exact h _ _

theorem readT (m : Tm) (r : Rows) (k) :
    readRows (m.liftTy k) r = readRows m r := by
  induction m generalizing k r with
  | var => rfl
  | app _ _ h w => simp only [Tm.liftTy,readRows,widthT,h,w]
  | lam _ _ h => simp only [Tm.liftTy,readRows,h]
  | inst _ _ h | gen _ h => exact h _ _

end Colour117

namespace Colour117
open F17 F17.CutSub R2Split Pure.Model17 F17.Tags17

def one (s : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => s i

def mass : Tm → (Nat → Nat) → Nat
  | .var i, s => s i
  | .app f u, s => mass f s + mass u s
  | .lam _ b, s => mass b (one s)
  | .gen b, s | .inst b _, s => mass b s

def before : Tm → (Nat → Nat) → Nat → Nat
  | .var _, _, _ => 0
  | .app f u, s, l =>
    if l < leaves f then before f s l else mass f s + before u s (l - leaves f)
  | .lam _ b, s, l => before b (one s) l
  | .gen b, s, l | .inst b _, s, l => before b s l

def sizes (u : Terms) := fun i => leaves (u i)
theorem sizesUp (u : Terms) : sizes (keepTm u) = one (sizes u) := by
  funext i; cases i with
  | zero => rfl
  | succ i => exact widthV (u i) 0

theorem sizesGen (u : Terms) : sizes (across u) = sizes u :=
  funext fun i => widthT (u i) 0

theorem massSub (m : Tm) (τ u) : leaves (subst τ u m) = mass m (sizes u) := by
  induction m generalizing τ u <;> simp_all [subst,leaves,mass,sizesUp,sizesGen]
  rfl

theorem rowExt (m : Tm) {r s} (e : ∀ l, l < leaves m → r l = s l) :
    readRows m r = readRows m s := by
  induction m generalizing r s with
  | var i => exact congrFun (e 0 (Nat.lt_succ_self 0)) i
  | app f u g h =>
    simp only [leaves] at e
    simp only [readRows]
    congr 1
    · exact g (fun l p => e l (by omega))
    · exact h (fun l p => e (leaves f+l) (by omega))
  | lam a b h =>
    apply congrArg absD
    funext x
    exact h (fun l p => congrArg (push x) (e l p))
  | inst _ _ h | gen _ h => exact h e

theorem readSub (m : Tm) (τ : Types) (u : Terms) (r : Rows) :
    readRows (subst τ u m) r =
      readRows m (fun q i => readRows (u i) (fun l => r (before m (sizes u) q + l))) := by
  induction m generalizing τ u r with
  | var i => simp [subst,readRows,before]
  | inst f a ih => exact ih _ _ _
  | gen b ih => simp only [subst,readRows,ih,before,sizesGen,across,readT]
  | app f x ih ik =>
    simp only [subst,readRows,ih,ik,massSub]
    congr 1
    · apply rowExt
      intro l p
      simp only [before,if_pos p]
    · congr 1
      funext q i
      simp [before,show ¬leaves f+q < leaves f by omega,Nat.add_assoc]
  | lam a b ih =>
    simp only [subst,readRows,ih,sizesUp,before]
    apply congrArg absD
    funext x
    congr 1
    funext q i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [keepTm,← insert_zero,push]
      exact readV _ _ _ _

end Colour117
````
