import FrontierResearch.Packing.Agree

namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

def enc (r : Ty) : Nat → Tm
  | 0 => lam r (lam (line r) (var 1))
  | m+1 => lam (P (word r m)) (lam (line r)
    (app (app (var 0) zero) (gen (lam (.var 0)
      (app (app (enc r m) (app (inst (var 2) (.var 0)) (var 0))) (tailOf r (var 1)))))))

def send (r m x s) := app (app (enc r m) x) s
def useAt (x : Tm) := app (inst (up x) (.var 0)) (var 0)
def reply (r m x s) := gen (lam (.var 0) (send r m (useAt x) (tailOf r (up s))))

variable {r : Ty} (v : Ty.ok 0 r)
include v

theorem encHas (m) : Has 0 [] (enc r m) (.arr (word r m) (storeTy r)) := by
  induction m with
  | zero => exact .lam v (.lam (lineOk v) (.var rfl))
  | succ m h =>
    have p := Pok (wordOk v m)
    have l := lineOk v
    refine .lam p (.lam l (.app (a := P r)
      (.app (a := N) (.var rfl) ((numeral 0).append _)) ?_))
    apply Has.gen
    simp only [List.map,liftClosed p,liftClosed l,liftClosed v]
    have b : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
    have x : Has 1 [.var 0,line r,P (word r m)] (var 2) (P (word r m)) := .var rfl
    exact .lam b (.app (.app ((more h).append _)
      (.app (instP x _ b) (.var rfl))) (.app ((more (shiftHas v)).append _) (.var rfl)))

omit v in
theorem empty (r x s) : Conv (send r 0 x s) x := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put]
  exact .refl

theorem sendMore (m x s) :
    Conv (send r (m+1) x s) (app (app s zero) (reply r m x s)) := by
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [Tm.put,subst (encHas v m),tailOf,subst (shiftHas v),zero,
    reply,send,useAt,up]
  exact .refl

/-- Only a finite prefix is inspected. There is no conversion premise
on x or on the two sequences as whole functions. -/
theorem respects (m x) {s t} (h : Agree m s t) :
    Conv (send r m x s) (send r m x t) := by
  induction m generalizing x s t with
  | zero => exact (empty _ _ _).trans (empty _ _ _).symm
  | succ m ih =>
    apply Conv.trans (sendMore v m _ _)
    apply Conv.trans _ (sendMore v m _ _).symm
    exact .app (agreeHead h) (.gen (.lam _ (ih _ (agreeTail v h))))

end F17.Packing
