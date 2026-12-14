import FrontierResearch.CarrierAmplification.Change

/-! The full rule for H(U) = Relative.T U entails an open
split at the very same carrier, by specializing the free result
and step. The term accepted by the split is an arbitrary variable. -/
namespace F17.CarrierAmplification.Full
open Tm F17.Stream FiniteSpecialisation.Relative
open FiniteSpecialisation.Check (sound norm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def alg (n y : Ty) := Ty.all (.arr (.arr a (n.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (T a) (y.liftAt 0))))

-- Context p,u,f,s,t,rec,j. In the lambda for z, j has index 7.
def adapt := gen (lam (.arr a (.var 2)) (lam (.arr a b) (lam (P a)
  (app (app (app (inst (var 3) a)
    (lam a (app (var 7) (app (var 3) (var 0))))) (var 1)) (var 0)))))

/-- ΛN X. λj rec t. ΛA. λs. t[A] (ΛB. λf u p. s[B] (j ∘ f) u p). -/
def generic := gen (gen (lam (.arr a b) (lam (.arr a (T b)) (lam (T a)
  (gen (lam (RAlg (.var 2) a) (app (inst (var 1) a) adapt)))))))

theorem genericTyped : Has 0 [] generic (.all (alg a (T a))) := sound rfl

def step (n : Ty) := inst generic n
def decode (n r) := app (inst r (T n)) (step n)

variable {n : Ty} {r c : Tm}

theorem typed (o : n.ok 0) : Has 0 [] (step n) (alg n (T n)) := by
  have h := Has.inst genericTyped o
  simpa [step,alg,T,a,RAlg,P,Ty.put,Ty.liftAt,liftClosed o,
    liftClosed (larger o),liftClosed (larger (larger o))] using h

theorem good (o : n.ok 0) : Ty.ok 0 (T n) := by
  simp [T,RAlg,a,P,Ty.ok,Ty.liftAt,liftClosed o,larger (larger o)]

theorem decoder (o : n.ok 0) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    Has 0 [] (decode n r) (.arr n (T n)) := by
  have t := Has.inst hr (good o)
  have k : Has 0 [] (inst r (T n)) (.arr (alg n (T n)) (.arr n (T n))) := by
    simpa [alg,T,a,RAlg,P,Ty.put,Ty.liftAt,liftClosed o,liftClosed (larger o),
      liftClosed (larger (larger o)),putClosed o,putClosed (larger o)] using t
  exact .app k (typed o)

/-- Substitute the result type, move the payload out of the way,
then substitute the step. -/
theorem specialize (hc : Has 0 [] c (.arr (T n) n))
    (hr : Has 0 [] r (Interaction.recursion n (T a))) (law : Algebra.Law n c r) :
    Conv (app (decode n r) (app c (var 0)))
      (app (app (app (inst (step n) n) (inst ident n)) (decode n r)) (var 0)) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (T n)).symm.trans
    ((Conv.inst (T n) (Conv.gen law)).trans (Conv.betaTy _ (T n)))
  have u := Conv.replace (Conv.replace t (T n) (var 1)) (alg n (T n)) (step n)
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,ident] at u
  exact u

def longStep (f u p : Ty) :=
  gen (lam f (lam u (lam p (app (app (app (inst (var 3) a)
    (lam a (app (var 3) (var 0)))) (var 1)) (var 0)))))

theorem cancel (f u p) : Conv (longStep f u p) (var 0) := by
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta f (inst (var 0) a))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta u (app (inst (var 1) a) (var 0)))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta p (app (app (inst (var 2) a) (var 1)) (var 0)))
  exact .lam _ (.app (.app (.app .refl (.eta a (var 2))) .refl) .refl)

theorem reduce (n : Ty) (k : Tm) :
    Conv (app (app (app (inst (step n) n) (inst ident n)) k) (var 0)) (var 0) := by
  apply Conv.trans (norm 24 (app (app (app (inst (step n) n) (inst ident n)) k) (var 0))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta ?_ (inst (var 0) a))
  exact .lam _ (.app .refl (cancel _ _ _))

theorem split (o : n.ok 0) (hc : Has 0 [] c (.arr (T n) n))
    (hr : Has 0 [] r (Interaction.recursion n (T a))) (law : Algebra.Law n c r) :
    Embeds 0 (T n) n c (decode n r) :=
  ⟨good o,o,hc,decoder o hr,(specialize hc hr law).trans (reduce _ _)⟩

theorem exclusion (o : n.ok 0) (g : check true n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r := fun law => necessary (split o hc hr law) g

end F17.CarrierAmplification.Full
