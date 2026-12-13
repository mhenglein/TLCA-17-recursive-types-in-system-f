import FrontierResearch.ExactStep.Cut
import FrontierResearch.SharedIteration.Quantified

/-! A policy can offer an arbitrary set of individually bad samples.
No finite list or common observation on their images is needed. -/
namespace F17.ExactStep
open Pure.Model Diagonal ProperSubtree
open Tags (ap bot cb tiny initial)
open Interaction (recursion)
open BooleanPairing.Head (pulse closedPulse lights miss lit)

def allow (n : Ty) (w : D) (bad : D → Prop) : Policy :=
  fun t q => t = n → q.holds w ∨ ∃ x, bad x ∧ q.holds x

theorem complete {n w bad} (o : n.ok 0) (rig : rigid n)
    (pass : holds (allow n w bad) n initial w) :
    accepts (allow n w bad) (allow n w bad) := by
  intro τ σ lt h t e
  by_cases v : ∃ j, t = Ty.var j
  · obtain ⟨j,rfl⟩ := v
    exact h j e
  rw [rig t ⟨v,τ,lt,e⟩]
  left
  change holds _ _ σ w
  rw [fixed o _ _ initial]
  exact pass

theorem samples {n c r f bad} (o : n.ok 0) (rig : rigid n)
    (hr : Has 0 [] r (recursion n f)) (law : Algebra.Law n c r)
    (reject : ∀ x, bad x → Closed x ∧ ¬ holds (allow n (start n c) bad) n initial x) :
    ¬ holds (allow n (start n c) bad) n initial (start n c) := by
  intro pass
  obtain ⟨v,q,h,misses⟩ := family o law hr (complete o rig pass)
    (fun _ e => False.elim ((differs _).2 e)) cb (S := fun x => x = bot) rfl pass
  rcases h.allowed rfl with hw|⟨x,b,hx⟩
  · exact misses bot cb rfl hw
  exact (reject x b).2 (h.inside _ (reject x b).1 hx)

def pulses (n : Ty) (x : D) := ∃ i : Ty, i.ok 0 ∧ i ≠ n ∧ x = pulse i

theorem allPulses {h c r f} (o : (FiniteWatch.form h).ok 0) (rig : rigid (FiniteWatch.form h))
    (hr : Has 0 [] r (recursion (FiniteWatch.form h) f)) (law : Algebra.Law (FiniteWatch.form h) c r) :
    let n := FiniteWatch.form h
    ¬ holds (allow n (start n c) (pulses n)) n initial (start n c) := by
  apply samples o rig hr law
  rintro _ ⟨i,oi,d,rfl⟩
  refine ⟨closedPulse i,?_⟩
  intro p
  have e : ap (ap (pulse i) (code i)) bot = bot :=
    p i oi tiny (fun h => False.elim (d h)) bot cb (basic _ _ _)
  have l := lights i
  rw [lit,e] at l
  exact l

/-- The greatest value passes every old pulse test but is not identity.
Thus such a test alone cannot recover the first map. -/
theorem control (l) :
    (FiniteWatch.observe l).test Fibre.hi ∧ Fibre.hi ≠ Joins.identity := by
  constructor
  · intro i _
    change lit i (ap Fibre.hi (pulse i))
    rw [lit,Fibre.hiAp (closedPulse _),Fibre.hiAp (show Closed (code i) from Tags.cp _),Fibre.hiAp cb]
    exact Ent.refl
  intro e
  have t := congrArg (fun a => ap a bot) e
  change ap Fibre.hi bot = ap Joins.identity bot at t
  rw [Fibre.hiAp cb,Joins.identity,Tags.eval Tags.Boundary.finId cb] at t
  exact (show bot .ground from t ▸ (show Fibre.hi .ground from Ent.refl))

end F17.ExactStep
