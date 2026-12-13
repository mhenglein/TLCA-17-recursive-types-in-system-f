import FrontierResearch.ProperSubtree.Example
import FrontierResearch.ProperSubtree.Identity
import FrontierResearch.ProperSubtree.Recognition
import FrontierResearch.ProperSubtree.Selector

/-! The old counterexample is preserved under its own policy. Check
the changed policy at exactly the same carrier, assignment and site. -/
namespace F17.ProperSubtree.Control
open Pure.Model Diagonal Diagonal.Pattern
open Tags (initial bot cb cp ap apBot eval constFin)
open Tags.Boundary (finId)
open Fibre (hi)
open Interaction (recursion)

def W := add Interval.policy n w
def σ : Tags.Assignment := fun _ => Interval.Q

theorem old : agrees (guard n w) τ initial ∧ fill τ a 0 = n ∧
    ¬ guard n w n (interp (guard n w) a initial) ∧
    holds (guard n w) (.all B) initial f ∧
    ¬ holds (guard n w) (Ty.put 0 a B) initial (ap f (tag a (coded τ))) :=
  ⟨control.2.1,control.2.2.1,control.2.2.2.2.2,receiver,breaks⟩

theorem excluded : ¬ agrees W τ initial := by
  intro h
  have y : Interval.Q.holds idI := by
    apply (Interval.original _).mpr
    intro i _ q _ x v u
    rw [idI,eval (constFin _) (show Closed (code i) from cp _),w,eval finId v]
    exact u
  have m : idI = bot := ((h 0).1 rfl idI).mpr y
  have e := congrArg (fun z => ap (ap z bot) hi) m
  simp only [idI,eval (constFin _) cb,w,eval finId (show Closed hi from cp _),apBot] at e
  exact Instances.different e

theorem admitted : agrees W τ σ :=
  fun _ => ⟨fun _ _ => Iff.rfl,fun e => False.elim ((show I ≠ n by decide) e)⟩

theorem restored : accepts W W := by
  have z : covers (Exact.scope I) true n := by simp [n,I,covers,Exact.scope,Ty.ok]
  have d : w ≠ hi := actual ▸ distinct Pattern.typed
  apply (Exact.ready Interval.solution (by decide) z).complete ⟨oi,oi⟩ d
  intro x v h
  rw [w,eval finId v]
  exact h

theorem application :
    ¬ agrees W τ initial ∧ agrees W τ σ ∧ W n (interp W a σ) ∧
    ∀ ρ, agrees W τ ρ → ∀ g, holds W (.all B) ρ g →
      holds W (Ty.put 0 a B) ρ (ap g (tag a (coded τ))) := by
  refine ⟨excluded,admitted,restored control.1 admitted a,?_⟩
  intro ρ h g v
  rw [packed control.1,substitute]
  exact v _ (filledClosed control.1 _ _) _ (restored control.1 h a)

theorem binder :
    ¬ pattern vv (.all (.var 1)) ∧
    fill τ Example.hole 0 = Example.N ∧ Example.hole ≠ Example.N ∧
    I ∈ below Example.N := by
  have z : fill τ Example.hole 0 = Example.N := rfl
  obtain ⟨i,_,p⟩ := inserted control.1 Example.boundary.2.2.2.1.1 z Example.boundary.2.2.2.2
  exact ⟨mismatch,z,Example.boundary.2.2.2.2,p⟩

/-- The same I occurs on opposite sides, with no closed arrow as a
strict subtree. The positive theorem alone cannot apply. -/
def mixedPayload := P (.arr I (.arr (Example.arg I) (.var 0)))
def mixedBody := Ty.arr (.arr mixedPayload (.var 0)) (.var 0)
def mixed := Ty.all mixedBody

theorem ok : mixed.ok 0 := by
  simp [mixed,mixedBody,mixedPayload,Example.arg,I,P,Ty.ok,Ty.liftAt]

theorem mixedTest :
    (∀ L, ¬ covers (upward L) true mixed) ∧ ¬ Returning.eligible mixed ∧
    ¬ MIterator.Shape true mixedBody ∧ (∀ ρ, ¬ Truth.means mixed ρ) ∧
    (∀ c r a f, Has 0 [] c (.arr a mixed) → Has 0 [] r (recursion mixed f) →
      ¬ Algebra.Law mixed c r) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [mixed,mixedBody,mixedPayload,Example.arg,I,P,Ty.ok,Ty.liftAt,covers,upward]
  · simp [mixed,mixedBody,mixedPayload,Example.arg,I,P,Ty.liftAt,Returning.eligible,
      Returning.vary,Returning.endsAt]
  · intro k
    have e := Example.required k
    simp [mixedBody,mixedPayload,Example.arg,I,P,Ty.liftAt,Example.nonreturn,Returning.endsAt] at e
  · intro ρ y
    apply y False
    intro p
    exact (Truth.poly _ _).mp p (fun _ x => x) (fun _ x => x)
  intro c r a f p v
  apply Interval.noRule ok _ _ p v <;>
    simp [mixed,mixedBody,mixedPayload,Example.arg,I,P,Ty.ok,Ty.liftAt,check,safe,
      Instances.sign,covers,Exact.scope]

/-- With just the carrier marked, O and I agree but X→X distinguishes
them. The two-mark comparison also watches O and is closed under put. -/
theorem finiteControl :
    Recognition.same [Example.oo] vv I ∧
    ¬ Recognition.same [Example.oo] (Ty.put 0 vv Example.xx) (Ty.put 0 I Example.xx) ∧
    Recognition.complete [Example.oo,vv] ∧
    ¬ Recognition.same [Example.oo,vv] vv I := by
  simp [Recognition.same,Recognition.complete,Example.oo,Example.xx,vv,I,Ty.put,Ty.ok,covers]

def alg (t : Ty) := Ty.all (.arr (.arr (.var 0) mixed)
  (.arr (.arr (.var 0) (.var 1)) (.arr t (.var 1))))
def handle := Tm.lam mixedPayload
  (.app (.app (.app (.inst (.var 0) I) ident) ident) (.lam I (.lam (.var 0) (.var 0))))
def reader (t : Ty) := Tm.gen (.lam (alg t) (.lam mixed (.app (.inst (.var 0) (.var 0)) handle)))

theorem readerHas {t : Ty} (u : t.ok 2) : Has 0 [] (reader t) (recursion mixed t) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have i : I.ok 1 := Stream.larger oi
  have j : mixedPayload.ok 1 := by simp [mixedPayload,P,Example.arg,I,Ty.ok,Ty.liftAt]
  have k : (alg t).ok 1 := ⟨⟨Nat.zero_lt_succ _,larger ok _⟩,
    ⟨⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,u,Nat.lt_succ_self _⟩⟩
  have h (Γ) : Has 1 Γ handle (.arr mixedPayload (.var 0)) := by
    apply Has.lam j
    have v : Has 1 (mixedPayload :: Γ) (.var 0) mixedPayload := .var rfl
    have z : Has 1 (mixedPayload :: Γ) (.inst (.var 0) I)
        (.arr I (.arr I (.arr (Example.arg I) (.var 0)))) := v.inst i
    have ii : Has 1 (mixedPayload :: Γ) ident I := .gen (.lam (Nat.zero_lt_succ _) (.var rfl))
    exact .app (.app (.app z ii) ii) (.lam i (.lam y (.var rfl)))
  simp only [recursion,F17.Stream.liftClosed ok]
  apply Has.gen
  apply Has.lam k
  apply Has.lam (Stream.larger ok)
  have x : Has 1 [mixed,alg t] (.var 0) mixed := .var rfl
  have b : Has 1 [mixed,alg t] (.inst (.var 0) (.var 0)) mixedBody := x.inst y
  exact .app b (h _)

theorem inhabited :
    Has 0 [] (.lam mixed (.var 0)) (.arr mixed mixed) ∧
    Has 0 [] (reader (.var 0)) (recursion mixed (.var 0)) ∧
    Has 0 [] (E mixed) (.arr (P mixed) mixed) ∧
    Has 0 [] (reader (P (.var 0))) (RType mixed) :=
  ⟨.lam ok (.var rfl),readerHas (Nat.zero_lt_succ _),Etyped ok,readerHas (Pok (Nat.zero_lt_succ _))⟩

end F17.ProperSubtree.Control
