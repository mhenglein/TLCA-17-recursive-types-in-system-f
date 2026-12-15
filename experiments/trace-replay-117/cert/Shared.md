# cert/Shared.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Parameter
open F17
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

namespace Parameter
open F17.CarrierAmplification.Continuation
open F17.Stream (larger putClosed liftClosed typeFree still subst)
open F17.FiniteSpecialisation.Relative Tm

variable {s : Ty} {c r : Tm}

def withDecoder (s : Ty) (r : Tm) := lam O (decode s (app r (var 0)))

theorem decoderTyped (o : s.ok 0)
    (hr : Has 0 [] r (.arr O (Interaction.recursion s (Z a)))) :
    Has 0 [] (withDecoder s r) (.arr O (.arr s (Z s))) := by
  apply Has.lam okO
  have t := Has.inst (Has.app (weaken hr [O]) (Has.var (i:=0) rfl)) (good o)
  have k : Has 0 [O] (inst (app r (var 0)) (Z s)) (.arr (alg s (Z s)) (.arr s (Z s))) := by
    simpa [alg,Z,a,Ty.put,Ty.liftAt,liftClosed o,liftClosed (larger o),
      putClosed o,putClosed (larger o)] using t
  exact .app k (weaken (typed o) [O])

theorem replaceAt {x y} (A B C : Ty) (h : Conv x y) (z g p : Tm) :
    Conv (put 0 p (put 1 (liftAt 0 g) (put 2 (liftAt 0 (liftAt 0 z)) x)))
      (put 0 p (put 1 (liftAt 0 g) (put 2 (liftAt 0 (liftAt 0 z)) y))) := by
  have h₁ := Conv.replace (.lam B (.lam C h)) A z
  have h₂ := (Conv.beta B _ g).symm.trans ((Conv.app h₁ .refl).trans (Conv.beta B _ g))
  exact (Conv.beta C _ p).symm.trans ((Conv.app h₂ .refl).trans (Conv.beta C _ p))

theorem specializeOpen (o : s.ok 0) (hc : Has 0 [] c (.arr O (.arr (Z s) s)))
    (hr : Has 0 [] r (.arr O (Interaction.recursion s (Z a))))
    (law : Algebra.Law s (app c (var 0)) (app r (var 0))) :
    AtParameter c (withDecoder s r) := by
  unfold Algebra.Law at law
  have t := (Conv.betaTy _ (Z s)).symm.trans
    ((Conv.inst (Z s) (Conv.gen law)).trans (Conv.betaTy _ (Z s)))
  have u := replaceAt O (alg s (Z s)) (Z s) t (var 1) (F17.CarrierAmplification.Continuation.step s) (var 0)
  simp [Algebra.foldAt,Algebra.under,putTy,put,liftTy,liftAt,Ty.put,
    (typeFree hc).1,(typeFree hc).2,(typeFree hr).1,(typeFree hr).2,
    still hc,still hr,subst hc,subst hr,still (typed o),subst (typed o),ident] at u
  have f := Conv.beta O (decode s (app r (var 0))) (var 1)
  simp [decode,put,subst hr,subst (typed o)] at f
  exact (Conv.app f .refl).trans (u.trans (reduce _ _))

theorem noSharedLaw (o : s.ok 0)
    (hc : Has 0 [] c (.arr O (.arr (Z s) s)))
    (hr : Has 0 [] r (.arr O (Interaction.recursion s (Z a)))) :
    ¬ Algebra.Law s (app c (var 0)) (app r (var 0)) := fun law =>
  noParameter o hc (decoderTyped o hr) (specializeOpen o hc hr law)

/-- Each individual type can be supplied by the extra parameter. -/
def takeAt (d : Ty) := lam O (inst (var 0) d)

theorem takeTyped {d} (o : Ty.ok 0 d) : Has 0 [] (takeAt d) (.arr O d) :=
  .lam okO (Has.inst (b:=.var 0) (.var rfl) o)

theorem bothTyped (o : s.ok 0) :
    ∃ e d, Has 0 [] e (.arr O (.arr (Z s) s)) ∧ Has 0 [] d (.arr O (.arr s (Z s))) ∧
      ¬ AtParameter e d := by
  have a := takeTyped (d:=.arr (Z s) s) ⟨good o,o⟩
  have b := takeTyped (d:=.arr s (Z s)) ⟨o,good o⟩
  exact ⟨_,_,a,b,noParameter o a b⟩

theorem identityOK (o : s.ok 0) :
    let f := lam O (lam s (var 0))
    Has 0 [] f (.arr O (.arr s s)) ∧ AtParameter f f := by
  refine ⟨.lam okO (.lam o (.var rfl)),?_⟩
  exact (F17.FiniteSpecialisation.Check.norm 10
    (app (app (lam O (lam s (var 0))) (var 1))
      (app (app (lam O (lam s (var 0))) (var 1)) (var 0)))).property

#print axioms noSharedLaw
#print axioms bothTyped
#print axioms identityOK
end Parameter
end Cut17.Numbered.Shadow

````
