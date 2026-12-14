import FrontierResearch.ChildRequests.Result
import FrontierResearch.ChoiceUnions.Results

/-! The package and the constructor with an arbitrary closed storage map. -/
namespace F17.EarlierChoice

open Tm
open FiniteSpecialisation.Relative (a b T)
open FiniteSpecialisation.Check (sound)
open F17.Stream (larger liftClosed putClosed)

def block (s : Ty) := Ty.all (.arr (.arr a s) (.arr (T a) b))

def box (s : Ty) := Ty.all (.arr (block s) a)

def store (s : Ty) (r : Tm) :=
  lam (T (box s)) (gen (lam (block s)
    (app (app (inst (var 0) (box s)) r) (var 1))))

theorem stored {s r} (hs : s.ok 0) (hr : Has 0 [] r (.arr (box s) s)) :
    (box s).ok 0 ∧ Has 0 [] (store s r) (.arr (T (box s)) (box s)) := by
  have hs2 : s.ok 2 := larger (larger hs)
  have ho : (box s).ok 0 := by
    simp [box, block, T, a, b, Ty.ok, Ty.liftAt, hs2, RAlg, P]
  have ho2 : (box s).ok 2 := larger (larger ho)
  have hb : Has 1 [block s, ((T (box s)).liftAt 0)] r (.arr (box s) s) := by
    exact Has.append (F17.Stream.more hr) _
  have hzero : Has 1 [block s, ((T (box s)).liftAt 0)] (var 0) (block s) := .var rfl
  have hone : Has 1 [block s, ((T (box s)).liftAt 0)] (var 1)
      ((T (box s)).liftAt 0) := .var rfl
  have hi : Has 1 [block s, ((T (box s)).liftAt 0)] (inst (var 0) (box s))
      (.arr (.arr (box s) s) (.arr ((T (box s)).liftAt 0) a)) := by
    have h := Has.inst hzero (larger ho)
    simpa [block, T, a, b, Ty.put, Ty.liftAt, liftClosed ho,
      liftClosed (larger ho), liftClosed ho2, putClosed hs, RAlg, P] using h
  have hbody : Has 1 [((T (box s)).liftAt 0)]
      (lam (block s) (app (app (inst (var 0) (box s)) r) (var 1)))
      (.arr (block s) a) := by
    apply Has.lam
    · simp [block, T, RAlg, P, a, b, Ty.ok, Ty.liftAt, hs2]
    exact Has.app (Has.app hi hb) hone
  have ht : (T (box s)).ok 0 := by
    simp [T, RAlg, P, a, Ty.ok, Ty.liftAt, ho2, liftClosed ho]
  have hg : Has 0 [T (box s)]
      (gen (lam (block s) (app (app (inst (var 0) (box s)) r) (var 1))))
      (box s) := by
    exact .gen hbody
  constructor
  · exact ho
  · exact .lam ht hg

end F17.EarlierChoice
