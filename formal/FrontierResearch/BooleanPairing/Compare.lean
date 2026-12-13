import FrontierResearch.BooleanPairing.Witness

namespace F17.BooleanPairing
open Tm
namespace Original
open FiniteSpecialisation (a)
abbrev U := FiniteSpecialisation.T false
abbrev c := FiniteSpecialisation.C false
abbrev d := FiniteSpecialisation.D false
theorem reader : Embeds 0 (F U) U c d := by
  have h : Ty.ok 0 U := by
    simp [U,FiniteSpecialisation.T,FiniteSpecialisation.H,FiniteSpecialisation.Q,
      FiniteSpecialisation.R,a,FiniteSpecialisation.bit,FiniteSpecialisation.sel,Ty.ok,Ty.liftAt]
  exact ⟨⟨okB,h⟩,h,(FiniteSpecialisation.typed false).1,(FiniteSpecialisation.typed false).2,
    FiniteSpecialisation.recovery false⟩
theorem pairing : Pair 0 U (pack U c) (proj U d 1) (proj U d 0) := toPair reader

def inhabitant := gen (lam (FiniteSpecialisation.H false a)
  (app (var 0) (FiniteSpecialisation.pack false a (app (var 3) (var 1)))))
theorem inhabited : Has 0 [] inhabitant U := FiniteSpecialisation.Check.sound rfl

theorem noEmpty {e} (he : Has 0 [] e (.arr U zero)) : False :=
  Truth.typing (.app he inhabited) (σ := fun _ => True) (by intro i t h; simp at h) False

end Original

namespace Witness
open FiniteSpecialisation (a)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def G := Ty.arr T T
-- In the unchanged syntax these two calls to C and D are absent.
def supplier := lam G (lam T (app (var 1) (app C (lam B
  (app (var 2) (app (var 2) (var 1)))))))
def client := lam (.arr G B) (app (lam (.arr G G)
  (app (var 0) (lam T (app (app D (var 0))
    (app (var 2) (app (var 1) (lam T (var 0)))))))) supplier)

theorem inserted : Has 0 [] client (.arr (.arr G B) G) := FiniteSpecialisation.Check.sound rfl

/-- Feed the actual open step the decoded input but a fixed result map. -/
def fallback := lam T (inst (app emptyMap (var 0)) a)
def one := gen (lam (alg T a) (lam T
  (app (app (app (inst (var 1) T) (inst ident T)) fallback) (app D (var 0)))))

theorem oneTyped : Has 0 [] one (.all (body T)) := FiniteSpecialisation.Check.sound rfl

def head := app (app (inst (var 1) T) (inst ident T)) fallback

theorem oneLayer : Conv (app (app (inst one a) (var 1)) (app C (var 0)))
    (app head (var 0)) := by
  apply Conv.trans _ (Conv.app (Conv.refl (x := head)) reader.left)
  apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  exact .refl

theorem selected : equation T C one := by
  unfold equation
  have h : Conv (app (decoder T one) (app C (var 0))) (var 0) := by
    apply Conv.trans _ reader.left
    apply Conv.trans (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
    apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
    apply Conv.trans (Conv.beta _ _ _)
    apply Conv.trans (Conv.lam _ (Conv.app (Conv.betaTy _ _) .refl))
    apply Conv.trans (Conv.lam _ (Conv.beta _ _ _))
    exact Conv.eta B (app D (app C (var 0)))
  apply Conv.trans h
  apply Conv.symm
  apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  apply Conv.trans (Conv.lam _ (Conv.app (Conv.betaTy _ _) .refl))
  apply Conv.trans (Conv.lam _ (Conv.beta _ _ _))
  exact Conv.eta B (var 0)

end Witness
end F17.BooleanPairing
