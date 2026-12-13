import FrontierResearch.Continuation.Bound
import FrontierResearch.Six.Infinite
import FrontierResearch.Positions.Bound

/-! An inhabited continuation type beyond the previous two grammars.
Both its binary test and its argument test have infinitely many rows. -/
namespace F17.Continuation.Example
open Pure.Model F17.Stream Tm
open Tags (ap bot cb codes absD eval finAp closedAbs constFin point token cp)
open Numerals (numeral computes loop loopClosed advances)

def M := Church.N
def body := Ty.arr (.arr M (.var 0)) (.var 0)
def N := wrap M
def startAtZero := gen (lam (.arr M (.var 0)) (app (var 0) Positions.Control.zero))

theorem simple : Six.Simple Six.numeral :=
  .arr (.arr (.var 0) (.var 0)) (.arr (.var 0) (.var 0))
theorem goodBody : Ty.ok 1 Six.numeral := Positions.Control.ok

theorem inhabit : Has 0 [] startAtZero N := by
  have c : Ty.ok 1 M := by simp [M,Church.N,Ty.ok]
  have a : Ty.ok 2 (.var 0) := Nat.zero_lt_succ 1
  exact .gen (.lam ⟨c,Nat.zero_lt_succ 0⟩ (.app (a := M) (.var rfl)
    (.gen (.lam ⟨a,a⟩ (.lam a (.var rfl))))))

theorem outside : ¬ Fibre.Body body ∧ ¬ Markers.Shape N := by
  have no : ¬ Fibre.Body M := by
    intro h
    unfold M Church.N at h
    cases h
  constructor
  · intro a
    cases a with
    | arr w _ => cases w with
      | arr u _ => exact no u
  · intro a
    cases a with
    | all w => cases w with
      | arr e _ _ => cases e with
        | arr u _ => exact no u

theorem self (n) : R M (numeral n) (numeral n) := by
  intro i c _ f g cf cg a x y cx cy b
  change c.rel (ap (Square.obs (numeral n) i f) x) (ap (Square.obs (numeral n) i g) y)
  rw [computes _ _ cf cx,computes _ _ cg cy]
  induction n with
  | zero => exact b
  | succ n ih => exact a _ _ (loopClosed n cf cx) (loopClosed n cg cy) ih

theorem unique {i j} (w : R M (numeral i) (numeral j)) : i = j := by
  have s := sameZero simple goodBody (Numerals.countClosed _) (Numerals.countClosed _) w
  let result (n) := ap (ap (slice (numeral n) 0) Numerals.step) (point (token 0))
  have r (n) : result n = point (token n) :=
    (computes n 0 Numerals.stepClosed (cp _)).trans (advances n)
  have d : result i = result j := by unfold result; rw [show slice _ 0 = _ from s]
  rw [r i,r j] at d
  exact Tags.unique (show point (token i) (token j) from
    d.symm ▸ (Ent.refl : point (token j) (token j)))

theorem infiniteInner : ¬ Fibre.Few (R M) := by
  intro f
  obtain ⟨i,j,l,e⟩ := Fibre.repeatRow f numeral
  exact Nat.ne_of_lt l (unique ((congrFun e _).mpr (self j)))

def send (n) := absD (fun _ => absD (fun k => ap k (numeral n)))

theorem sent (n i) {k} (ck : Closed k) : ap (slice (send n) i) k = ap k (numeral n) := by
  rw [slice,send,eval (constFin _) (codes.valid _)]
  exact eval (finAp Tags.Boundary.finId (constFin _)) ck

theorem sentRel (n) : R N (send n) (send n) := by
  apply (wrapTest M _ _).mpr
  intro i c _ k l ck cl h
  rw [sent _ _ ck,sent _ _ cl]
  exact h _ _ (Numerals.countClosed _) (Numerals.countClosed _) (self _)

theorem infiniteOuter : ¬ Fibre.Few (R N) := by
  intro f
  obtain ⟨i,j,l,e⟩ := Fibre.repeatRow f send
  have w := (wrapTest M _ _).mp ((congrFun e _).mpr (sentRel j))
    0 (Positions.interp (Markers.test (Markers.all 1)) M Positions.σ) (.inl rfl)
    ident ident identClosed identClosed (by
      intro x y cx cy a
      rw [identAp cx,identAp cy]
      exact a)
  rw [sent _ _ identClosed,sent _ _ identClosed,
    identAp (Numerals.countClosed _),identAp (Numerals.countClosed _)] at w
  exact Nat.ne_of_lt l (unique w)

end F17.Continuation.Example
