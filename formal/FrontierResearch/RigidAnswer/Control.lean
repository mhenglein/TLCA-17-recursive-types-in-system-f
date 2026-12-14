import FrontierResearch.RigidAnswer.Iterator

/-! The open example meets both general tests. It has the iterator
computation, and even the full recursor type is inhabited separately. -/
namespace F17.RigidAnswer
open Pure.Model Diagonal
open Tags (ap closedAp)

/-- An open syntactic retraction reflects membership at each answer. -/
theorem retractTest {k u v e d} (h : Embeds k u v e d) (a : Tags.Can) {x} (cx : Closed x) :
    test a v (ap (raw I e) x) ↔ test a u x := by
  refine ⟨fun j => ?_,typed h.code a x cx⟩
  have l (m t) (y : Has k [] m t) :
      val m (coded (base I)) (push x Stream.Raw.empty) = raw I m := by
    have z := upTm m 0 x (coded (base I)) Stream.Raw.empty
    rw [(Stream.closed y (Nat.zero_le 0)).1,insert_zero] at z
    exact z
  have eq := sound h.left (valid (base I)) (Stream.Raw.valid.pushD cx)
  change ap (val d _ _) (ap (val e _ _) x) = x at eq
  rw [l _ _ h.decode,l _ _ h.code] at eq
  have z := typed h.decode a _ (closedAp (closedRaw I e) x) j
  rwa [eq] at z

namespace Spikes.Example
open Tm FiniteSpecialisation

def embed := lam Church.C (gen (lam step (app (inst (var 1) (.var 0))
  (app (inst (var 0) (.var 0)) (lam (.var 0) (var 0))))))

def liftStep := gen (lam (.arr (.var 0) (.var 1)) (lam payload
  (app (var 2) (lam (.arr (.var 1) (.var 2)) (app (var 1)
    (lam (.var 0) (app (var 1) (app (var 3) (var 0)))))))))

def project := lam M (gen (lam (.arr Church.input (.var 0))
  (app (inst (var 1) (.var 0)) liftStep)))

theorem retract : Embeds 1 Church.C M embed project := by
  refine ⟨Church.valid,by simp [M,MIterator.carrier,MIterator.body,MIterator.step,
    MIterator.stepBody,payload,Ty.ok,Ty.liftAt],Check.sound rfl,Check.sound rfl,?_⟩
  apply Conv.trans (Check.norm 20 (app project (app embed (var 0)))).property
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (.arr Church.input (.var 0)) (inst (var 0) (.var 0)))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.eta Church.input (var 0))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.eta (.arr (.var 0) (.var 1)) (var 0))
  exact .lam _ (.app .refl (.eta (.var 0) (var 0)))

theorem notFormula : ¬ Formula (fun a => test a M) := by
  intro h
  apply Church.obstruction
  exact (Church.reindex h (ap (raw I embed)) (fun _ _ => closedAp (closedRaw _ _) _)).equiv
    fun a _ c => retractTest retract a c

def recStepType := Ty.all (.arr (.arr (.var 0) ((M.liftAt 0).liftAt 0))
  (.arr (.arr (.var 0) (.var 1)) (.arr payload (.var 1))))
def toAnswer := gen (lam (.arr (.var 0) (.var 2)) (lam payload (app (var 0) (var 1))))
def absurdAt (t) := lam vv (inst (var 0) t)

/-- Instantiate the step at O. Its last argument is constant at the
answer extracted by the iterator. -/
def inhabit := gen (lam recStepType (lam (M.liftAt 0)
  (app (app (app (inst (var 1) vv) (absurdAt (M.liftAt 0))) (absurdAt (.var 0)))
    (lam (.arr vv (.var 1)) (app (inst (var 1) (.var 1)) toAnswer)))))

theorem inhabited : Has 1 [] inhabit (recTy M) := Check.sound rfl

theorem boundary :
    (¬ Formula (fun a => test a M)) ∧ (¬ Polarity.testable true 0 M) ∧
    Has 1 [] wrap (.arr (body M) M) ∧ Has 1 [] run (ArbitraryCarrier.iterator M payload) ∧
    ArbitraryCarrier.iterLaw M wrap run ∧ Has 1 [] inhabit (recTy M) ∧
    (∀ c r, Has 1 [] c (.arr (body M) M) → Has 1 [] r (recTy M) → ¬ Algebra.Law M c r) :=
  ⟨notFormula,distinction.1,types.1,types.2,iterate,inhabited,distinction.2.2⟩

end Spikes.Example
end F17.RigidAnswer
