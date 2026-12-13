import FrontierResearch.Stream.Case

namespace F17.Stream
open Tm

/-- C x t = t z (ΛB. λb. x[B] b (λm. t (s m))). -/
def code (n m : Ty) (z s : Tm) :=
  lam (P (box n)) (lam (seq m) (app (app (var 0) z)
    (gen (lam (.var 0) (app (app (inst (var 2) (.var 0)) (var 0))
      (lam n (app (var 2) (app s (var 0)))))))))

/-- With j the index of b, give the stored value to a reader p. -/
def pack (j : Nat) := lam (P O) (app (inst (var 0) (.var 0)) (var (j+1)))

/-- D y[B] b f = y (h (pack B b) f). -/
def decode (n m : Ty) (h : Tm) :=
  lam (box m) (gen (lam (.var 0) (lam (seq n)
    (app (var 2) (app (app h (pack 1)) (var 0))))))

theorem instP {k Γ t f} (p : Has k Γ f (P t)) (b : Ty) (hb : b.ok k) :
    Has k Γ (inst f b) (.arr b t) := by
  have e := Has.inst p hb
  simpa [Ty.put] using e

theorem codeTyped {n m z s h} (q : Case n m z s h) :
    Has 0 [] (code n m z s) (.arr (P (box n)) (box m)) := by
  have hn := okBox q.input
  have hm : Ty.ok 0 (seq m) := ⟨q.output,okCell⟩
  refine .lam (Pok hn) (.lam hm (.app (a := P O) (.app (.var rfl) (q.zero.append _)) ?_))
  apply Has.gen
  simp only [List.map,liftClosed hm,liftClosed (Pok hn)]
  have b : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  apply Has.lam b
  have x : Has 1 [.var 0,seq m,P (box n)] (var 2) (P (box n)) := .var rfl
  exact .app (.app (instP x (.var 0) b) (.var rfl))
    (.lam (larger q.input) (.app (.var rfl) (.app ((more q.step).append _) (.var rfl))))

theorem decodeTyped {n m z s h} (q : Case n m z s h) :
    Has 0 [] (decode n m h) (.arr (box m) (P (box n))) := by
  have hn := okBox q.input
  have hm := okBox q.output
  refine .lam hm (.gen ?_)
  simp only [List.map,liftClosed hn,liftClosed hm]
  refine .lam (Nat.zero_lt_succ 0) (.lam (larger (a := seq n) ⟨q.input,okCell⟩)
    (.app (a := seq m) (.var rfl) (.app (.app ((more q.choose).append _) ?_) (.var rfl))))
  have p : Has 1 [P O,seq n,.var 0,box m] (var 0) (P O) := .var rfl
  exact .lam (larger (a := P O) okCell.1)
    (.app (instP p (.var 0) (Nat.zero_lt_succ 0)) (.var rfl))

end F17.Stream
