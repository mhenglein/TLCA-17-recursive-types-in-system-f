import FrontierResearch.LayerRecovery.Signal
import FrontierResearch.FiniteSpecialisation.Joint
import FrontierResearch.PositiveRequests.Choice

/-! The actual iterator of the Joint package is a split epimorphism
after reordering its arguments. -/
namespace F17.IteratorSection
open Tm
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (N H pack runI)
open FiniteSpecialisation.Check (sound norm ok)

def M := Ty.all (.arr (FiniteSpecialisation.Joint.K a) a)
def project := lam N (gen (lam (FiniteSpecialisation.Joint.K a) (app (app (inst runI a) (var 0)) (var 1))))

-- z,l,v,u,p,f,h,m. The reader field has to return B.
def transported := gen (lam a (app (var 2) (app (var 5) (app (inst (var 4) a) (var 0)))))
-- k,l,v,u,p,f,h,m
def again := lam (FiniteSpecialisation.Joint.K a) (app (app (inst (var 0) (.var 1))
  (lam (.var 1) (app (var 3) (app (var 6) (var 0))))) (var 4))
-- p,f,h,m
def pushStep := gen (lam (.arr a (.var 1)) (lam (F17.P a)
  (app (var 2) (pack (.var 1) (app (var 2) (app (app (var 0) transported) again))))))
def inject := lam M (gen (lam (H a) (app (inst (var 1) a) pushStep)))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem projectHas : Has 0 [] project (.arr N M) := sound rfl
theorem injectHas : Has 0 [] inject (.arr M N) := sound rfl

theorem short : Conv (gen (lam (.arr a (.var 1)) (lam (F17.P a)
    (app (app (inst (var 2) a) (lam a (app (var 2) (var 0)))) (var 0))))) (var 0) := by
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (.arr a (.var 1)) (inst (var 0) a))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta (F17.P a) (app (inst (var 1) a) (var 0)))
  exact .lam _ (.app (.app .refl (.eta a (var 1))) .refl)

theorem split : Embeds 0 M N inject project := by
  refine ⟨ok rfl,ok rfl,injectHas,projectHas,?_⟩
  apply Conv.trans (norm 32 (app project (app inject (var 0)))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (FiniteSpecialisation.Joint.K a) (inst (var 0) a))
  exact .lam _ (.app .refl short)

end F17.IteratorSection
