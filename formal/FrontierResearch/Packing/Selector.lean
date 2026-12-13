import FrontierResearch.Packing.Word

/-! A sequence beginning with a new entry. In the step of the Church
iterator, (e,i) is replaced by (s i,next i). Pairs only need an eliminator
at the type of entries. -/
namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

def zero := gen (lam (.arr (.var 0) (.var 0)) (lam (.var 0) (var 0)))
def num : Nat → Tm
  | 0 => zero
  | n+1 => app next (num n)

theorem numeral (n) : Has 0 [] (num n) N := by
  induction n with
  | zero =>
    have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
    exact .gen (.lam ⟨a,a⟩ (.lam a (.var rfl)))
  | succ _ h => exact .app Church.typed h

def elim (r) := Ty.arr (entry r) (.arr N (entry r))
def pair (r) := Ty.arr (elim r) (entry r)
def seed (r) := lam (entry r) (lam (elim r) (app (app (var 0) (var 1)) zero))
def step (r) := lam (line r) (lam (pair r) (lam (elim r) (app (var 1)
  (lam (entry r) (lam N (app (app (var 2) (app (var 4) (var 0))) (app next (var 0))))))))
def pick (r) := lam (entry r) (lam N (var 1))
def run (r a s n) := app (app (inst n (pair r)) (app (step r) s)) (app (seed r) a)
def pushLine (r) := lam (entry r) (lam (line r) (lam N
  (app (run r (var 2) (var 1) (var 0)) (pick r))))

variable {r : Ty} (v : Ty.ok 0 r)
include v

theorem elimOk : Ty.ok 0 (elim r) := ⟨entryOk v,nOk,entryOk v⟩
theorem pairOk : Ty.ok 0 (pair r) := ⟨elimOk v,entryOk v⟩

theorem seedHas : Has 0 [] (seed r) (.arr (entry r) (pair r)) :=
  .lam (entryOk v) (.lam (elimOk v) (.app (a := N)
    (.app (a := entry r) (.var rfl) (.var rfl)) ((numeral 0).append _)))

theorem stepHas : Has 0 [] (step r) (.arr (line r) (.arr (pair r) (pair r))) :=
  .lam (lineOk v) (.lam (pairOk v) (.lam (elimOk v)
    (.app (a := elim r) (.var rfl) (.lam (entryOk v) (.lam nOk
      (.app (a := N) (.app (a := entry r) (.var rfl)
        (.app (a := N) (.var rfl) (.var rfl))) (.app (Church.typed.append _) (.var rfl))))))))

theorem pickHas : Has 0 [] (pick r) (elim r) := .lam (entryOk v) (.lam nOk (.var rfl))

theorem pushHas : Has 0 [] (pushLine r) (.arr (entry r) (.arr (line r) (line r))) := by
  have i : Has 0 [N,line r,entry r] (inst (var 0) (pair r))
      (.arr (.arr (pair r) (pair r)) (.arr (pair r) (pair r))) :=
    .inst (Has.var (a := N) rfl) (pairOk v)
  exact .lam (entryOk v) (.lam (lineOk v) (.lam nOk (.app
    (.app (.app i (.app ((stepHas v).append _) (.var rfl)))
      (.app ((seedHas v).append _) (.var rfl))) ((pickHas v).append _))))

end F17.Packing
