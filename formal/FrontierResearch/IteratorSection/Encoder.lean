import FrontierResearch.IteratorSection.Section

/-! Simulate the first map by observing each child with the same
iterator step. U is arbitrary throughout. -/
namespace F17.IteratorSection
open Tm F17.Stream
open FiniteSpecialisation.Relative (T a)
open FiniteSpecialisation.Check (sound)

-- x,p,r,j,k,t,π
def relay := gen (lam (.arr a (.var 2)) (lam (.arr a (.var 1)) (lam (P a)
  (app (app (inst (var 3) a)
    (lam a (app (inst (app (var 6) (app (var 3) (var 0))) (.var 1)) (var 4)))) (var 0)))))

def general := gen (lam (.arr a M) (lam (T a)
  (gen (lam (FiniteSpecialisation.Joint.K a) (app (inst (var 1) a) relay)))))

theorem poly : Has 0 [] general (.all (.arr (.arr a M) (.arr (T a) M))) := sound rfl

def core (u π) := app (inst general u) π
def encoder (u η π) := comp (T u) η (core u π)

variable {u : Ty} {η π : Tm} (s : Embeds 0 M u η π)
include s

theorem coreHas : Has 0 [] (core u π) (.arr (T u) M) := by
  have ho : Ty.ok 0 M := s.source
  have instTy := Has.inst poly s.target
  have h : Has 0 [] (inst general u) (.arr (.arr u M) (.arr (T u) M)) := by
    have e : Ty.put 0 u (T (.var 0)) = T u := LayerRecovery.replacement u
    simpa only [Ty.put,putClosed ho,e,a,Nat.lt_irrefl,↓reduceIte] using instTy
  exact .app h s.decode

theorem encoderHas : Has 0 [] (encoder u η π) (.arr (T u) u) :=
  compTyped (LayerRecovery.good s.target) s.code (coreHas s)

theorem equation (x) : Conv (app π (app (encoder u η π) x)) (app (core u π) x) :=
  (Conv.app .refl (compApply s.code.bound (coreHas s).bound x)).trans (s.atTerm _)

end F17.IteratorSection
