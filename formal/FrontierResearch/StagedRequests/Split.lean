import FrontierResearch.PositiveRequests.Syntax
import FrontierResearch.Growth.Probe

/-! Keep only two literal tags in both programs. The conversion is
open and still tests every good row at every stage. -/
namespace F17.StagedRequests
open Pure.Model Growth FiniteSpecialisation.Relative
open Diagonal (vv validVV raw closedRaw val coded base upTm sound valid)
open Finite (mark)
open Tags (ap)

def program (e : Tm) := raw vv (mark vv e)
def encode (e : Tm) (x : Row) := act (diag (program e)) x

theorem closed (e x) : good (encode e x) := goodAct (fun _ => closedRaw _ _) _

def free (W : Policy) := (∀ q, W vv q) ∧ ∀ q, W I q

theorem ready {W} (u : free W) : Ready vv W :=
  ⟨by simpa [Diagonal.other] using u.2,u.1 _⟩

variable {n : Ty} {e d : Tm}

theorem inverse (h : Embeds 0 (T n) n e d) {x} (hx : Closed x) :
    ap (program d) (ap (program e) x) = x := by
  have lift (m t) (p : Has 0 [] m t) :
      val (mark vv m) (coded (base vv)) (push x Stream.Raw.empty) = program m := by
    have k := upTm (mark vv m) 0 x (coded (base vv)) Stream.Raw.empty
    rw [← Finite.upTerm,Stream.still p,insert_zero] at k
    exact k
  have rig : Diagonal.rigid vv := Diagonal.unique (by simp [vv,Diagonal.bare,Ty.ok])
  have eq := sound (Finite.conversion validVV rig h.left)
    (valid (base vv)) (Stream.Raw.valid.pushD hx)
  simp only [mark,val,lift _ _ h.decode,lift _ _ h.code] at eq
  exact eq

theorem reflect {W m x} (h : Embeds 0 (T n) n e d) (a : free W) (hx : good x) :
    holds W n initial m (encode e x) ↔ holds W (T n) initial m x := by
  constructor
  · intro v
    have u := typed validVV (ready a) h.decode m (Nat.zero_le _) _ (closed e x) v
    have eq : act (diag (program d)) (encode e x) = x := funext fun j => inverse h (hx j)
    rwa [← eq]
  · exact typed validVV (ready a) h.code m (Nat.zero_le _) x hx

end F17.StagedRequests
