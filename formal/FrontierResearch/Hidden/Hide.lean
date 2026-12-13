import FrontierResearch.Hidden.Meaning

/-! The hidden type X receives a relation chosen separately at each pair
of steps. Their recursive arguments must respect it. -/
namespace F17.Hidden
open Tm Pure.Model Positions F17.Stream
open Tags (ap bot cb closedAp closedVal)

variable {f : Ty} {j : Tm} (hj : Has 0 [] j (sectionTy f))

theorem calls {x k l} {q : Can} (a : Closed x) (e : q.rel (call k x) bot) :
    check base (.arr (.var 0) (.var 1)) (insertAt 0 (rect x bot) (insertAt 0 q σ))
      (recur k) (recur l) := by
  intro u v _ _ h
  change q.rel (ap (recur k) u) (ap (recur l) v)
  rcases show (rect x bot).rel u v from h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [strict,strict]; exact q.base
  · rw [strict,recur,Tags.eval (callFin _) a]; exact e

include hj

theorem compareAt {q : Can} {k l x} (a : Closed x)
    (e : q.rel (call k x) bot)
    (h : check base (step f) (insertAt 0 q σ) k l) :
    q.rel (ask k (inject j x)) (ask l (inject j bot)) :=
  h () (rect x bot) trivial _ _ (recurClosed k) (recurClosed l)
    (calls a e) _ _ (injClosed x) (injClosed bot)
    (related hj q _ a cb (Or.inr ⟨rfl,rfl⟩))

/-- The marker can only answer when the step itself is greatest.
There it suffices to compare the ordinary bottom children. -/
theorem hidden :
    check base (M f) σ (ap (Raw.value (wrap f)) (inject j tip))
      (ap (Raw.value (wrap f)) (inject j bot)) := by
  intro i q _ k l a _ h
  change q.rel (ap (ap _ bot) k) (ap (ap _ bot) l)
  rw [compute f (injClosed _) a,compute f (injClosed _) (by assumption)]
  by_cases e : k Tok.ground
  · have z : q.rel (call k bot) bot := by simp [call,q.base]
    have b := compareAt hj cb z h
    rw [high a e] at b ⊢
    simpa only [ask,bigAp] using b
  · have z : q.rel (call k tip) bot := by rw [call,tips a e]; exact q.base
    exact compareAt hj tipClosed z h

end F17.Hidden
