import FrontierResearch.Finite.Tag

/-! This is a transformation of raw syntax only. It need not give
new typing derivations for the transformed terms. -/
namespace F17.Finite
open Diagonal Tm

def mark (n : Ty) : Tm → Tm
  | .var i => .var i
  | .app f x => .app (mark n f) (mark n x)
  | .lam a b => .lam (pick n a) (mark n b)
  | .inst f a => .inst (mark n f) (pick n a)
  | .gen b => .gen (mark n b)

theorem upType {n} (o : Ty.ok 0 n) (t k) :
    mark n (Tm.liftTy k t) = (mark n t).liftTy k := by
  induction t generalizing k <;> simp_all only [mark,liftTy,up o]

theorem putType {n} (o : Ty.ok 0 n) (r : rigid n) (t k a) :
    mark n (Tm.putTy k a t) = (mark n t).putTy k (pick n a) := by
  induction t generalizing k a <;> simp_all only [mark,putTy,up o,Finite.put o r]

theorem upTerm (n t k) : mark n (Tm.liftAt k t) = (mark n t).liftAt k := by
  induction t generalizing k <;> simp_all only [mark,liftAt]

theorem putTerm {n} (o : Ty.ok 0 n) (t k x) :
    mark n (Tm.put k x t) = Tm.put k (mark n x) (mark n t) := by
  induction t generalizing k x with
  | var i => by_cases u : i < k <;> by_cases e : i = k <;> simp [mark,Tm.put,u,e]
  | _ => simp_all only [mark,Tm.put,upType o,upTerm]

theorem conversion {n x y} (o : Ty.ok 0 n) (r : rigid n) (h : Conv x y) :
    Conv (mark n x) (mark n y) := by
  induction h with
  | refl => exact .refl
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b
  | app _ _ a b => exact .app a b
  | lam _ _ a => exact .lam _ a
  | gen _ a => exact .gen a
  | inst _ _ a => exact .inst _ a
  | beta => rw [putTerm o]; exact .beta _ _ _
  | betaTy => rw [putType o r]; exact .betaTy _ _
  | eta => rw [mark,mark,upTerm]; exact .eta _ _
  | etaTy => rw [mark,mark,upType o]; exact .etaTy _

theorem transport {n c r} (o : Ty.ok 0 n) (g : rigid n) (h : Algebra.Law n c r) :
    Algebra.Law n (mark n c) (mark n r) := by
  have p := conversion o g h
  simp only [Algebra.foldAt,Algebra.under,ident,mark,upTerm,upType o,up o,same] at p
  exact p

end F17.Finite
