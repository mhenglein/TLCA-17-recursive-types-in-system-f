import FrontierResearch.OpenResidual.Bridge
import FrontierResearch.Axes.Programs
import FrontierResearch.Erase
import FrontierResearch.Model

/-! Two consequences of the same open case program. The failure of reversal
at N uses fresh variables alone. The failure of isomorphism at T is for
every pair, including pairs unrelated to the two split maps. -/
namespace F17.OpenResidual
open Tm

/-- Apply the case program to c : O and the constant function returning d : O.
The two answer variables have indices 0 and 1 in the outer context. -/
def separate := app (app (answer Stream.O) (var 0)) (lam N (var 2))

theorem separateTyped : Has 0 [Stream.O, Stream.O] separate (.arr N Stream.O) :=
  Check.sound rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem succNeZero (x : Tm) : ¬ Conv (app succ x) zero := by
  have z : Conv (app separate zero) (var 0) :=
    (Check.weak 32 (app separate zero)).property
  have s : Conv (app separate (app succ x)) (var 1) :=
    (Check.weak 48 (app separate (app succ x))).property
  intro e
  exact Pure.Model.distinct (erase_conv (z.symm.trans ((Conv.app .refl e.symm).trans s)))

theorem proper : Embeds 0 N N succ pred ∧ ¬ LeftInv succ pred := by
  have ok := samePosition.input
  refine ⟨⟨ok, ok, succTyped, predTyped, predSucc⟩, ?_⟩
  intro e
  have r : Embeds 0 N N pred succ := ⟨ok, ok, predTyped, succTyped, e⟩
  exact succNeZero _ (r.atTerm zero)

def T := Stream.box N

theorem both : Axes.Mutual 0 (P T) T :=
  ⟨⟨_, _, boxSplit⟩, ⟨_, _, reverseEmbedding boxSplit.target⟩⟩

theorem different : ¬ Axes.Isomorphic 0 (P T) T := by
  rintro ⟨_, _, h, k⟩
  exact Axes.noIso h k

end F17.OpenResidual
