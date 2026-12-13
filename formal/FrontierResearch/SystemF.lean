/- Church-style System F. The two sorts of indices are independent. -/
namespace F17

inductive Ty where
  | var (i : Nat)
  | arr (a b : Ty)
  | all (b : Ty)
  deriving DecidableEq, Repr

namespace Ty
def ok (n : Nat) : Ty → Prop
  | var i => i < n
  | arr a b => a.ok n ∧ b.ok n
  | all b => b.ok (n+1)

def liftAt (k : Nat) : Ty → Ty
  | var i => var (if i < k then i else i+1)
  | arr a b => arr (a.liftAt k) (b.liftAt k)
  | all b => all (b.liftAt (k+1))

def put (k : Nat) (u : Ty) : Ty → Ty
  | var i => if i < k then var i else if i = k then u else var (i-1)
  | arr a b => arr (put k u a) (put k u b)
  | all b => all (put (k+1) (u.liftAt 0) b)

@[simp] theorem cancel (t u : Ty) (k : Nat) :
    put k u (t.liftAt k) = t := by
  induction t generalizing k u with
  | var i =>
    by_cases h : i < k
    · simp [liftAt, put, h]
    · have a : ¬ i+1 < k := by omega
      have b : i+1 ≠ k := by omega
      simp [liftAt, put, h, a, b]
  | arr a b ha hb => simp [liftAt, put, ha, hb]
  | all b hb => simp [liftAt, put, hb]
end Ty

inductive Tm where
  | var (i : Nat)
  | app (f x : Tm)
  | lam (a : Ty) (b : Tm)
  | inst (f : Tm) (a : Ty)
  | gen (b : Tm)
  deriving DecidableEq, Repr

namespace Tm

def liftTy (k : Nat) : Tm → Tm
  | var i => var i
  | app f x => app (f.liftTy k) (x.liftTy k)
  | lam a b => lam (a.liftAt k) (b.liftTy k)
  | inst f a => inst (f.liftTy k) (a.liftAt k)
  | gen b => gen (b.liftTy (k+1))

def putTy (k : Nat) (u : Ty) : Tm → Tm
  | var i => var i
  | app f x => app (f.putTy k u) (x.putTy k u)
  | lam a b => lam (Ty.put k u a) (b.putTy k u)
  | inst f a => inst (f.putTy k u) (Ty.put k u a)
  | gen b => gen (b.putTy (k+1) (u.liftAt 0))

def liftAt (k : Nat) : Tm → Tm
  | var i => var (if i < k then i else i+1)
  | app f x => app (f.liftAt k) (x.liftAt k)
  | lam a b => lam a (b.liftAt (k+1))
  | inst f a => inst (f.liftAt k) a
  | gen b => gen (b.liftAt k)

def put (k : Nat) (u : Tm) : Tm → Tm
  | var i => if i < k then var i else if i = k then u else var (i-1)
  | app f x => app (put k u f) (put k u x)
  | lam a b => lam a (put (k+1) (u.liftAt 0) b)
  | inst f a => inst (put k u f) a
  | gen b => gen (put k (u.liftTy 0) b)

def bound (k : Nat) : Tm → Prop
  | var i => i < k
  | app f x => f.bound k ∧ x.bound k
  | lam _ b => b.bound (k+1)
  | inst f _ => f.bound k
  | gen b => b.bound k

theorem untouched {t : Tm} {k : Nat} (h : t.bound k) (u : Tm) :
    put k u t = t := by
  induction t generalizing k u with
  | var i => exact if_pos h
  | app f x hf hx => rw [put, hf h.1, hx h.2]
  | lam a b hb => rw [put, hb h]
  | inst f a hf => rw [put, hf h]
  | gen b hb => rw [put, hb h]
end Tm

/-- Type context length n and most recent term hypothesis first.
    The gen rule weakens every assumption across the new type binder. -/
inductive Has : Nat → List Ty → Tm → Ty → Prop where
  | var {n} {Γ : List Ty} {i : Nat} {a} : Γ[i]? = some a → Has n Γ (.var i) a
  | app {n Γ f x a b} : Has n Γ f (.arr a b) → Has n Γ x a → Has n Γ (.app f x) b
  | lam {n Γ a b t} : Ty.ok n a → Has n (a :: Γ) t b → Has n Γ (.lam a t) (.arr a b)
  | inst {n Γ f a b} : Has n Γ f (.all b) → Ty.ok n a →
      Has n Γ (.inst f a) (Ty.put 0 a b)
  | gen {n Γ t b} : Has (n+1) (Γ.map (Ty.liftAt 0)) t b → Has n Γ (.gen t) (.all b)

theorem Has.bound {n Γ t a} (h : Has n Γ t a) : t.bound Γ.length := by
  induction h with
  | var h => exact List.getElem?_eq_some_iff.mp h |>.choose
  | app _ _ hf hx => exact ⟨hf, hx⟩
  | lam _ _ hb => exact hb
  | inst _ _ hf => exact hf
  | gen _ hb => rw [List.length_map] at hb; exact hb

/-- A raw conversion relation. Typing is required of the proposed maps
    separately. No semantic equality rule is present. -/
inductive Conv : Tm → Tm → Prop where
  | refl {x} : Conv x x
  | symm {x y} : Conv x y → Conv y x
  | trans {x y z} : Conv x y → Conv y z → Conv x z
  | app {f g x y} : Conv f g → Conv x y → Conv (.app f x) (.app g y)
  | lam (a) {x y} : Conv x y → Conv (.lam a x) (.lam a y)
  | gen {x y} : Conv x y → Conv (.gen x) (.gen y)
  | inst (a) {x y} : Conv x y → Conv (.inst x a) (.inst y a)
  | beta (a b u) : Conv (.app (.lam a b) u) (Tm.put 0 u b)
  | betaTy (b a) : Conv (.inst (.gen b) a) (b.putTy 0 a)
  | eta (a f) : Conv (.lam a (.app (f.liftAt 0) (.var 0))) f
  | etaTy (f) : Conv (.gen (.inst (f.liftTy 0) (.var 0))) f

theorem Conv.replace {f g : Tm} (h : Conv f g) (a : Ty) (u : Tm) :
    Conv (Tm.put 0 u f) (Tm.put 0 u g) :=
  (Conv.beta a f u).symm.trans ((Conv.app (.lam a h) .refl).trans (.beta a g u))

end F17
