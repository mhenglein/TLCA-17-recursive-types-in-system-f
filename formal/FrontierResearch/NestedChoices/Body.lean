import FrontierResearch.ChoiceUnions.Results

/-! F(X) has a single occurrence of X under two arrow domains.
The step transports it using the first map of the full rule. -/
namespace F17.NestedChoices
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing)
open FiniteSpecialisation.Relative (T a b)
open TraceRelabeling (forest Node leaf Jty Y)
open MarkedObservations (member fitsMembers)

open Tm F17.Stream
open FiniteSpecialisation.Check (sound norm)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def F (t : Ty) := Ty.all (.arr (.arr (T a) (.arr (t.liftAt 0) a)) a)

def alg (n y : Ty) := Ty.all (.arr (.arr a (n.liftAt 0))
  (.arr (.arr a (y.liftAt 0)) (.arr (F a) (y.liftAt 0))))

-- ΛN X. λj rec p. ΛY. λk. p[Y] (λh x. k h (j x))
def generic := gen (gen (lam (.arr a b) (lam (.arr a (F b)) (lam (F a)
  (gen (lam (.arr (T a) (.arr (.var 2) a)) (app (inst (var 1) a)
    (lam (T a) (lam b (app (app (var 2) (var 1)) (app (var 5) (var 0))))))))))))

theorem genericTyped : Has 0 [] generic (.all (alg a (F a))) := sound rfl

def step (n : Ty) := inst generic n
def decode (n r) := app (inst r (F n)) (step n)

variable {n : Ty} {r c : Tm}

theorem typed (o : n.ok 0) : Has 0 [] (step n) (alg n (F n)) := by
  have h := Has.inst genericTyped o
  simpa [step,alg,F,T,a,RAlg,P,Ty.put,Ty.liftAt,liftClosed o,
    liftClosed (larger o),liftClosed (larger (larger o))] using h

theorem okF (o : n.ok 0) : Ty.ok 0 (F n) := by
  simp [F,T,RAlg,a,P,Ty.ok,Ty.liftAt,liftClosed o,larger o]

theorem decoder (o : n.ok 0) (hr : Has 0 [] r (Interaction.recursion n (F a))) :
    Has 0 [] (decode n r) (.arr n (F n)) := by
  have t := Has.inst hr (okF o)
  have k : Has 0 [] (inst r (F n)) (.arr (alg n (F n)) (.arr n (F n))) := by
    simpa [alg,F,T,a,RAlg,P,Ty.put,Ty.liftAt,liftClosed o,liftClosed (larger o),
      liftClosed (larger (larger o)),putClosed o,putClosed (larger o)] using t
  exact .app k (typed o)

/-- Substitute the result type, move the payload out of the way,
then substitute the step. -/
theorem specialize (hc : Has 0 [] c (.arr (F n) n))
    (hr : Has 0 [] r (Interaction.recursion n (F a))) (law : Algebra.Law n c r) :
    Conv (app (decode n r) (app c (var 0)))
      (app (app (app (inst (step n) n) (inst ident n)) (decode n r)) (var 0)) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (F n)).symm.trans
    ((Conv.inst (F n) (Conv.gen law)).trans (Conv.betaTy _ (F n)))
  have u := Conv.replace (Conv.replace t (F n) (var 1)) (alg n (F n)) (step n)
  simp [Algebra.foldAt,Algebra.under,putTy,put,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,ident] at u
  exact u

def longStep (h x : Ty) :=
  lam h (lam x (app (app (var 2) (var 1)) (var 0)))

theorem cancel (h x) : Conv (longStep h x) (var 0) := by
  apply Conv.trans _ (Conv.eta h (var 0))
  exact .lam _ (.eta x (app (var 1) (var 0)))

theorem reduce (n : Ty) (k : Tm) :
    Conv (app (app (app (inst (step n) n) (inst ident n)) k) (var 0)) (var 0) := by
  apply Conv.trans (norm 24 (app (app (app (inst (step n) n) (inst ident n)) k) (var 0))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  refine Conv.trans ?_ (Conv.eta ?_ (inst (var 0) a))
  exact .lam _ (.app .refl (cancel _ _))

theorem split (o : n.ok 0) (hc : Has 0 [] c (.arr (F n) n))
    (hr : Has 0 [] r (Interaction.recursion n (F a))) (law : Algebra.Law n c r) :
    Embeds 0 (F n) n c (decode n r) :=
  ⟨okF o,o,hc,decoder o hr,(specialize hc hr law).trans (reduce _ _)⟩

end F17.NestedChoices
