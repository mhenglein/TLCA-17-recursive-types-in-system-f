import FrontierResearch.BooleanPairing.Tree

namespace F17.BooleanPairing
open Tm

/-- Just the two projections, with a shared binary term in context [t,t]. -/
structure Pair (n : Nat) (t : Ty) (p l r : Tm) : Prop where
  ok : Ty.ok n t
  pair : Has n [t,t] p t
  left : Has n [] l (.arr t t)
  right : Has n [] r (.arr t t)
  fst : Conv (app l p) (var 1)
  snd : Conv (app r p) (var 0)

def proj (t : Ty) (d : Tm) (i : Nat) := lam t (app (app d (var 0)) (bit i))

theorem toPair {n t c d} (h : Embeds n (F t) t c d) :
    Pair n t (pack t c) (proj t d 1) (proj t d 0) := by
  have maps (i : Nat) (hi : i < 2) : Has n [] (proj t d i) (.arr t t) := by
    apply Has.lam h.target
    apply Has.app (a := B) (.app (h.decode.append [t]) (.var rfl))
    apply Has.gen
    apply Has.lam (a := .var 0) (n := n+1) (Nat.zero_lt_succ n)
    apply Has.lam (a := .var 0) (n := n+1) (Nat.zero_lt_succ n)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> exact .var rfl
  refine ⟨h.target,packTyped h.target h.code,maps 1 (by decide),maps 0 (by decide),?_,?_⟩
  · apply Conv.trans (Conv.beta _ _ _)
    rw [put,put,untouched (k := 0) h.decode.bound]
    exact (projections h).1
  · apply Conv.trans (Conv.beta _ _ _)
    rw [put,put,untouched (k := 0) h.decode.bound]
    exact (projections h).2

theorem proper {n t p l r} (h : Pair n t p l r) :
    ∃ s, Embeds n t t s l ∧ Embeds n t t s r ∧ ¬ LeftInv s l := by
  let k := lam t (lam t p)
  have kh : Has n [] k (.arr t (.arr t t)) := .lam h.ok (.lam h.ok h.pair)
  let s := lam t (app (app k (var 0)) (var 0))
  have sh : Has n [] s (.arr t t) :=
    .lam h.ok (.app (.app (kh.append [t]) (.var rfl)) (.var rfl))
  have fix {m : Tm} {j} (v : m.bound (j+1)) : put j (var j) m = m := by
    induction m generalizing j with
    | var i =>
      have a : i < j+1 := v
      rcases (show i < j ∨ i = j by omega) with b | rfl <;> simp [put, *]
    | app _ _ a b => rw [put,a v.1,b v.2]
    | lam _ _ a => simp [put,liftAt,a v]
    | inst _ _ a => rw [put,a v]
    | gen _ a => simp [put,liftTy,a v]
  have red : Conv (app s (var 0)) (put 0 (var 0) p) := by
    apply Conv.trans (Conv.beta _ _ _)
    simp [put,untouched (k := 0) kh.bound]
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    rw [put,show liftAt 0 (var 0) = var 1 from rfl,fix (j := 1) h.pair.bound]
    exact Conv.beta _ _ _
  have a := Conv.replace h.fst t (var 0)
  have b := Conv.replace h.snd t (var 0)
  simp [put,untouched (k := 0) h.left.bound] at a
  simp [put,untouched (k := 0) h.right.bound] at b
  have u : Embeds n t t s l := ⟨h.ok,h.ok,sh,h.left,(Conv.app .refl red).trans a⟩
  have v : Embeds n t t s r := ⟨h.ok,h.ok,sh,h.right,(Conv.app .refl red).trans b⟩
  refine ⟨s,u,v,?_⟩
  intro rev
  have w : Embeds n t t l s := ⟨h.ok,h.ok,h.left,sh,rev⟩
  exact Pure.Model.distinct (erase_conv (show Conv (var 0) (var 1) from
    h.snd.symm.trans ((Conv.app .refl (w.atTerm p).symm).trans
      ((v.atTerm _).trans h.fst))))

end F17.BooleanPairing
