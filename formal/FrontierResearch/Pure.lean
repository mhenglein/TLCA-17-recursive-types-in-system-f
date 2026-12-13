/-!
# Untyped βη separation

This file uses ordinary de Bruijn indices.  `shift` raises free indices by one,
and `subst0` replaces the outermost variable, lowering indices above it.
-/

namespace Pure

inductive T where
  | var (n : Nat)
  | app (f a : T)
  | lam (b : T)
deriving Repr, DecidableEq

open T

def shiftAt (cutoff : Nat) : T → T
  | var n => if cutoff ≤ n then var (n + 1) else var n
  | app f a => app (shiftAt cutoff f) (shiftAt cutoff a)
  | lam b => lam (shiftAt (cutoff + 1) b)

def shift (t : T) : T := shiftAt 0 t

def substAt (cutoff : Nat) (arg : T) : T → T
  | var n =>
      if n < cutoff then var n
      else if n = cutoff then arg
      else var (n - 1)
  | app f a => app (substAt cutoff arg f) (substAt cutoff arg a)
  | lam b => lam (substAt (cutoff + 1) (shift arg) b)

def subst0 (body arg : T) : T := substAt 0 arg body

inductive Conv : T → T → Prop where
  | refl (t : T) : Conv t t
  | symm {t u : T} : Conv t u → Conv u t
  | trans {t u v : T} : Conv t u → Conv u v → Conv t v
  | app {f f' a a' : T} : Conv f f' → Conv a a' → Conv (app f a) (app f' a')
  | lam {b b' : T} : Conv b b' → Conv (lam b) (lam b')
  | beta (body arg : T) : Conv (app (lam body) arg) (subst0 body arg)
  | eta (f : T) : Conv (lam (app (shift f) (var 0))) f

end Pure
