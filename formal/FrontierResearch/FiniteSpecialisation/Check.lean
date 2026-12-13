import FrontierResearch.SystemF
namespace F17.FiniteSpecialisation
open Tm
-- Local copy of the two proof-producing checkers from #55 OpenResidual/Case.lean.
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
end F17.FiniteSpecialisation
