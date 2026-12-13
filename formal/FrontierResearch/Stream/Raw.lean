import FrontierResearch.Stream.Example
import FrontierResearch.Fibre.Body

/-! Two necessary conditions on any possible successor.
The open equations allow arbitrary closed values in the raw model. -/
namespace F17.Stream.Raw
open Tm Pure.Model
open Tags (ap absD val cp cb bot eval)
open Fibre (hi hiAp)

def empty : Env := fun _ => bot
def value (t : Tm) := val t empty empty

theorem valid : Valid empty := fun _ => cb

theorem ignore {t a} (c : Has 0 [] t a) (x r) :
    val t empty (push x r) = val t empty r := by
  simpa [insert_zero,still c] using Tags.upTm t 0 x empty r

variable {n m z s h} (q : Case n m z s h)
include q

theorem first {a f} (ca : Closed a) (cf : Closed f) :
    ap (ap (ap (value h) a) f) (value z) = a := by
  have e := Tags.sound q.first valid ((valid.pushD cf).pushD ca)
  simp only [val,ignore q.choose,ignore q.zero] at e
  exact e

theorem next {a f v} (ca : Closed a) (cf : Closed f) (cv : Closed v) :
    ap (ap (ap (value h) a) f) (ap (value s) v) = ap f v := by
  have e := Tags.sound q.next valid (((valid.pushD cf).pushD cv).pushD ca)
  simp only [val,ignore q.choose,ignore q.step] at e
  exact e

theorem inject {x y} (a : Closed x) (b : Closed y)
    (e : ap (value s) x = ap (value s) y) : x = y := by
  let f := absD (fun u => u)
  have cf : Closed f := Tags.closedAbs Tags.Boundary.finId (fun _ k => k)
  have l := next q cb cf a
  have r := next q cb cf b
  rw [e,r] at l
  exact (eval Tags.Boundary.finId a).symm.trans (l.symm.trans (eval Tags.Boundary.finId b))

/-- The zero branch cannot already contain the response at s bottom. -/
theorem separate : ¬ Square.subsetD (ap (value s) bot) (value z) := by
  intro le
  have e := Square.monoArg le (ap (ap (value h) bot) hi)
  have ch : Closed hi := cp .ground
  rw [next q cb ch cb,first q cb ch,hiAp cb,hi,Square.bt,Square.bz] at e
  exact Nat.not_succ_le_zero _ e

theorem live : ap (value s) bot ≠ bot := by
  intro e
  apply separate q
  rw [e]
  exact fun _ a => False.elim a

end F17.Stream.Raw
