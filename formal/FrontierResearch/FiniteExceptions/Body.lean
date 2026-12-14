import FrontierResearch.EmptyPath.Results

/-! The open step at this body specializes as in C100.
W(B) is passed intact and no operation on a closed input is assumed. -/
namespace F17.FiniteExceptions
open Tm F17.Stream FiniteSpecialisation.Relative
open NestedChoices (W)
open FiniteSpecialisation.Check (sound norm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def stepBody (x y : Ty) := Ty.all (.arr (.arr a (x.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (W a) (y.liftAt 0))))

def G (t : Ty) := Ty.all (.arr (stepBody (t.liftAt 0) a) a)

def alg (n y : Ty) := Ty.all (.arr (.arr a (n.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (G a) (y.liftAt 0))))

-- Context p,u,f,s,t,rec,j. In the lambda for z, j has index 7.
def adapt := gen (lam (.arr a (.var 2)) (lam (.arr a b) (lam (W a)
  (app (app (app (inst (var 3) a)
    (lam a (app (var 7) (app (var 3) (var 0))))) (var 1)) (var 0)))))

/-- ΛN X. λj rec t. ΛA. λs. t[A] (ΛB. λf u p. s[B] (j ∘ f) u p). -/
def generic := gen (gen (lam (.arr a b) (lam (.arr a (G b)) (lam (G a)
  (gen (lam (stepBody (.var 2) a) (app (inst (var 1) a) adapt)))))))

theorem genericTyped : Has 0 [] generic (.all (alg a (G a))) := sound rfl

def step (n : Ty) := inst generic n
def decode (n r) := app (inst r (G n)) (step n)

variable {n : Ty} {r c : Tm}

theorem typed (o : n.ok 0) : Has 0 [] (step n) (alg n (G n)) := by
  have h := Has.inst genericTyped o
  simpa [step,alg,G,a,stepBody,W,Ty.put,Ty.liftAt,liftClosed o,
    liftClosed (larger o),liftClosed (larger (larger o))] using h

theorem good (o : n.ok 0) : Ty.ok 0 (G n) := by
  simp [G,stepBody,a,W,Ty.ok,Ty.liftAt,liftClosed o,larger (larger o)]

theorem decoder (o : n.ok 0) (hr : Has 0 [] r (Interaction.recursion n (G a))) :
    Has 0 [] (decode n r) (.arr n (G n)) := by
  have t := Has.inst hr (good o)
  have k : Has 0 [] (inst r (G n)) (.arr (alg n (G n)) (.arr n (G n))) := by
    simpa [alg,G,a,stepBody,W,Ty.put,Ty.liftAt,liftClosed o,liftClosed (larger o),
      liftClosed (larger (larger o)),putClosed o,putClosed (larger o)] using t
  exact .app k (typed o)

/-- Substitute the result type, move the payload out of the way,
then substitute the step. -/
theorem specialize (hc : Has 0 [] c (.arr (G n) n))
    (hr : Has 0 [] r (Interaction.recursion n (G a))) (law : Algebra.Law n c r) :
    Conv (app (decode n r) (app c (var 0)))
      (app (app (app (inst (step n) n) (inst ident n)) (decode n r)) (var 0)) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (G n)).symm.trans
    ((Conv.inst (G n) (Conv.gen law)).trans (Conv.betaTy _ (G n)))
  have u := Conv.replace (Conv.replace t (G n) (var 1)) (alg n (G n)) (step n)
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,ident] at u
  exact u

theorem reduce (n : Ty) (k : Tm) :
    Conv (app (app (app (inst (step n) n) (inst ident n)) k) (var 0)) (var 0) := by
  apply Conv.trans (norm 24 (app (app (app (inst (step n) n) (inst ident n)) k) (var 0))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta ?_ (inst (var 0) a))
  exact .lam _ (.app .refl (CarrierAmplification.Full.cancel _ _ _))

theorem split (o : n.ok 0) (hc : Has 0 [] c (.arr (G n) n))
    (hr : Has 0 [] r (Interaction.recursion n (G a))) (law : Algebra.Law n c r) :
    Embeds 0 (G n) n c (decode n r) :=
  ⟨good o,o,hc,decoder o hr,(specialize hc hr law).trans (reduce _ _)⟩

end F17.FiniteExceptions
