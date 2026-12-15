# cert/Source.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import FrontierResearch.CarrierAmplification.Change
namespace F17.CarrierAmplification.Continuation
open Tm F17.Stream FiniteSpecialisation.Relative
open FiniteSpecialisation.Check (sound norm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Z (n : Ty) := Ty.all (.arr (.arr (n.liftAt 0) a) a)
def alg (n y : Ty) := Ty.all (.arr (.arr a (n.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (Z a) (y.liftAt 0))))

-- ΛN X. λj r q. ΛA. λf:N→A. q[A] (λx:X. f(j x))
def generic := gen (gen (lam (.arr a b) (lam (.arr a (Z b)) (lam (Z a)
  (gen (lam (.arr (.var 2) a) (app (inst (var 1) a)
    (lam b (app (var 1) (app (var 4) (var 0)))))))))))

theorem genericTyped : Has 0 [] generic (.all (alg a (Z a))) := sound rfl
def step (n : Ty) := inst generic n
def decode (n r) := app (inst r (Z n)) (step n)

variable {n : Ty} {r c : Tm}

theorem typed (o : n.ok 0) : Has 0 [] (step n) (alg n (Z n)) := by
  have h := Has.inst genericTyped o
  simpa [step,alg,Z,a,Ty.put,Ty.liftAt,liftClosed o,
    liftClosed (larger o)] using h

theorem good (o : n.ok 0) : Ty.ok 0 (Z n) := by
  simp [Z,a,Ty.ok,liftClosed o,larger o]

theorem decoder (o : n.ok 0) (hr : Has 0 [] r (Interaction.recursion n (Z a))) :
    Has 0 [] (decode n r) (.arr n (Z n)) := by
  have t := Has.inst hr (good o)
  have k : Has 0 [] (inst r (Z n)) (.arr (alg n (Z n)) (.arr n (Z n))) := by
    simpa [alg,Z,a,Ty.put,Ty.liftAt,liftClosed o,liftClosed (larger o),
      putClosed o,putClosed (larger o)] using t
  exact .app k (typed o)

theorem specialize (hc : Has 0 [] c (.arr (Z n) n))
    (hr : Has 0 [] r (Interaction.recursion n (Z a))) (law : Algebra.Law n c r) :
    Conv (app (decode n r) (app c (var 0)))
      (app (app (app (inst (step n) n) (inst ident n)) (decode n r)) (var 0)) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (Z n)).symm.trans
    ((Conv.inst (Z n) (Conv.gen law)).trans (Conv.betaTy _ (Z n)))
  have u := Conv.replace (Conv.replace t (Z n) (var 1)) (alg n (Z n)) (step n)
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,ident] at u
  exact u

theorem reduce (n : Ty) (k : Tm) :
    Conv (app (app (app (inst (step n) n) (inst ident n)) k) (var 0)) (var 0) := by
  apply Conv.trans (norm 16 (app (app (app (inst (step n) n) (inst ident n)) k) (var 0))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta ?_ (inst (var 0) a))
  exact .lam _ (.app .refl (.eta (n.liftAt 0) (var 0)))

theorem split (o : n.ok 0) (hc : Has 0 [] c (.arr (Z n) n))
    (hr : Has 0 [] r (Interaction.recursion n (Z a))) (law : Algebra.Law n c r) :
    Embeds 0 (Z n) n c (decode n r) :=
  ⟨good o,o,hc,decoder o hr,(specialize hc hr law).trans (reduce _ _)⟩

#check split
#print axioms split
end F17.CarrierAmplification.Continuation

````
