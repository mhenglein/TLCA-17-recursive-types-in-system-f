import FrontierResearch.RigidAnswer.Exclusion
import FrontierResearch.Packing.Word

/-! The bound X precedes the fresh result Y, then the original A.
The specialization is at the original carrier and on a free input. -/
namespace F17.RigidAnswer
open Tm

def payload := Ty.arr (.arr (.var 0) (.var 2)) (.var 2)
def recTy (n : Ty) := Interaction.recursion n payload
def alg (n : Ty) :=
  Ty.all (.arr (.arr (.var 0) (n.liftAt 0))
    (.arr (.arr (.var 0) ((body n).liftAt 0))
      (.arr (.arr (.arr (.var 0) (.var 1)) (.var 1)) ((body n).liftAt 0))))

/-- ΛX. λj r p k. p (λx. k (j x)). -/
def recover (n : Ty) :=
  gen (lam (.arr (.var 0) (n.liftAt 0))
    (lam (.arr (.var 0) ((body n).liftAt 0))
      (lam (.arr (.arr (.var 0) (.var 1)) (.var 1))
        (lam (.arr (n.liftAt 0) (.var 1))
          (app (var 1) (lam (.var 0) (app (var 1) (app (var 4) (var 0)))))))))

def decoder (n : Ty) (r : Tm) := app (inst r (body n)) (recover n)
variable {k : Nat} {n : Ty} {c r : Tm}

theorem okBody (o : n.ok (k+1)) : (body n).ok (k+1) :=
  ⟨⟨o,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem okStep (o : n.ok (k+1)) : Has (k+1) [] (recover n) (alg n) := by
  have x : Ty.ok (k+2) (.var 0) := Nat.zero_lt_succ _
  have a : Ty.ok (k+2) (.var 1) := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  apply Has.gen
  apply Has.lam
  · exact ⟨x,Ty.up o 0⟩
  apply Has.lam
  · exact ⟨x,Ty.up (okBody o) 0⟩
  apply Has.lam
  · exact ⟨⟨x,a⟩,a⟩
  apply Has.lam
  · exact ⟨Ty.up o 0,a⟩
  exact .app (a := .arr (.var 0) (.var 1)) (.var rfl)
    (.lam x (.app (a := n.liftAt 0) (.var rfl) (.app (a := .var 0) (.var rfl) (.var rfl))))

theorem okDecoder (o : n.ok (k+1)) (hr : Has (k+1) [] r (recTy n)) :
    Has (k+1) [] (decoder n r) (.arr n (body n)) := by
  have u := Has.inst hr (okBody o)
  have v : Has (k+1) [] (inst r (body n)) (.arr (alg n) (.arr n (body n))) := by
    simpa [recTy,Interaction.recursion,payload,alg,Ty.put,Ty.liftLift] using u
  exact .app v (okStep o)

theorem recoverLaw (n) (f : Tm) :
    Conv (app (app (app (inst (recover n) n) (inst ident n)) f) (var 0)) (var 0) := by
  unfold recover
  apply Conv.trans (Conv.app (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp only [putTy,put,Ty.put,Ty.cancel,liftAt,ident]
  apply Conv.trans (Conv.lam _ (Conv.app .refl (Conv.lam _ (Conv.app .refl
    (Conv.app (Conv.betaTy _ _) .refl)))))
  apply Conv.trans (Conv.lam _ (Conv.app .refl (Conv.lam _ (Conv.app .refl (Conv.beta _ _ _)))))
  apply Conv.trans _ (Conv.eta (.arr n (.var 0)) (var 0))
  exact .lam _ (.app .refl (.eta n (var 0)))

theorem split (o : n.ok (k+1)) (hc : Has (k+1) [] c (.arr (body n) n))
    (hr : Has (k+1) [] r (recTy n)) (law : Algebra.Law n c r) :
    Embeds (k+1) (body n) n c (decoder n r) := by
  refine ⟨okBody o,o,hc,okDecoder o hr,?_⟩
  unfold Algebra.Law at law
  have u := (Conv.betaTy _ (body n)).symm.trans
    ((Conv.inst (body n) (Conv.gen law)).trans (Conv.betaTy _ (body n)))
  have v := Conv.replace (Conv.replace u (body n) (var 1)) (alg n) (recover n)
  have keep {m t} (p : Has (k+1) [] m t) (j : Nat) (w : Tm) : put j w m = m :=
    (Stream.closed p (Nat.zero_le j)).2 w
  have under {m t} (p : Has (k+1) [] m t) : Algebra.under m = m.liftTy 0 := by
    rw [Algebra.under, ← Packing.apart, ← Packing.apart, (Stream.closed p (Nat.zero_le 0)).1,
      (Stream.closed p (Nat.zero_le 0)).1]
  simp [Algebra.foldAt, under hc, under hr, putTy,put,Ty.put,ident,keep hc,keep hr] at v
  exact v.trans (recoverLaw n (decoder n r))

theorem necessary (o : n.ok (k+1)) (hc : Has (k+1) [] c (.arr (body n) n))
    (hr : Has (k+1) [] r (recTy n)) (law : Algebra.Law n c r) : ¬ separated n :=
  mixed_required (split o hc hr law)

theorem necessaryLinked (o : n.ok (k+1)) (hc : Has (k+1) [] c (.arr (body n) n))
    (hr : Has (k+1) [] r (recTy n)) (law : Algebra.Law n c r) : ¬ detached 0 n :=
  linked_required (split o hc hr law)

theorem necessaryLarge (o : n.ok (k+1)) (hc : Has (k+1) [] c (.arr (body n) n))
    (hr : Has (k+1) [] r (recTy n)) (law : Algebra.Law n c r) : ¬ covered 0 n :=
  large_required (split o hc hr law)

theorem necessaryLogic (o : n.ok (k+1)) (hc : Has (k+1) [] c (.arr (body n) n))
    (hr : Has (k+1) [] r (recTy n)) (law : Algebra.Law n c r) :
    ¬ Formula (fun a => test a n) :=
  notFirstOrder (split o hc hr law)

end F17.RigidAnswer
