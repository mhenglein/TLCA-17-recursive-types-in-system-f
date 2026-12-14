import FrontierResearch.IteratorH.Base

/-! The two typings separately, genuine iteration, and the transport
of a hypothetical H split along two retractions. -/
namespace F17.Layered.IteratorH
open Tm
open FiniteSpecialisation.Relative (T)
open LimitChoices.Iteration (wrap iter typed typedIter law ok)
open ArbitraryCarrier (iterator iterLaw)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- At X and f:X→O a payload of H(X) can supply O.
def readStep := Tm.gen (Tm.lam (.arr a (.var 1)) (Tm.lam (.arr a Stream.O) (Tm.lam (P a)
  (app (var 4) (app (var 2) (app (inst (var 0) I) ident))))))

def toEmpty := Tm.lam M (app (inst (var 0) Stream.O)
  (Tm.gen (Tm.lam (.arr a Stream.O) (Tm.lam H (app (inst (var 0) Stream.O) readStep)))))

def toBody := Tm.lam M (inst (app toEmpty (var 0)) (T M))
def fullStep := Ty.all (.arr (.arr a M) (.arr (.arr a (.var 1)) (.arr H (.var 1))))
def inhabit := Tm.gen (Tm.lam fullStep (Tm.lam M (inst (app toEmpty (var 0)) a)))

theorem controls :
    M.ok 0 ∧ Has 0 [] wrap (.arr (T M) M) ∧ Has 0 [] iter (iterator M H) ∧
    iterLaw M wrap iter ∧ Has 0 [] toEmpty (.arr M Stream.O) ∧
    Has 0 [] toBody (.arr M (T M)) ∧ Has 0 [] inhabit (Interaction.recursion M H) :=
  ⟨ok,typed,typedIter,law,FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl⟩

theorem through {x y z e d f g} (u : Embeds 0 x y e d) (v : Embeds 0 y z f g) :
    Embeds 0 x z (comp x f e) (comp z d g) := by
  refine ⟨u.source,v.target,compTyped u.source v.code u.code,
    compTyped v.target u.decode v.decode,?_⟩
  apply Conv.trans (compApply u.decode.bound v.decode.bound _)
  apply Conv.trans (Conv.app .refl (Conv.app .refl (compApply v.code.bound u.code.bound _)))
  exact (Conv.app .refl (v.atTerm _)).trans u.left

theorem transport {n e d f g i l}
    (u : Embeds 0 M n e d) (v : Embeds 0 n M f g) (k : Embeds 0 (T n) n i l) :
    ∃ C D, Embeds 0 (T M) M C D := by
  let F := LayerRecovery.action
  have b : Embeds 0 (T M) (T n) (F.map M n e) (F.map n M d) :=
    ⟨F.good u.source,F.good u.target,F.mapped u.source u.target u.code,
      F.mapped u.target u.source u.decode,F.split u _⟩
  exact ⟨_,_,through (through b k) v⟩

end F17.Layered.IteratorH
