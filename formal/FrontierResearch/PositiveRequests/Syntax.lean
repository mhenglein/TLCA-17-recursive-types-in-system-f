import FrontierResearch.PositiveRequests.Boundary

/-! Eliminate all numerical parameters from the syntax statement. -/
namespace F17.PositiveRequests
open FiniteSpecialisation.Relative Instances
open Joins (direct)

/-- true denotes a position positive in a domain of the carrier,
hence negative in the whole carrier. -/
def inspect (p : Bool) : Ty → Prop
  | .var _ => True
  | .arr a b => inspect (!p) a ∧ inspect p b
  | .all t => (p = false → sign false 0 t ∨ direct 0 t) ∧ inspect p t

def easy : Ty → Prop
  | .var _ => True
  | .arr a b => inspect true a ∧ easy b
  | .all t => easy t

def cost : Ty → Nat
  | .var _ => 0
  | .arr a b => max (cost a) (cost b)
  | .all t => max (Probes.width t) (cost t)

theorem budget {m p t} (h : inspect p t) (lt : cost t < m) : Joins.check m p t := by
  induction t generalizing p with
  | var => trivial
  | arr _ _ ha hb =>
    simp only [cost,Nat.max_lt] at lt
    exact ⟨ha h.1 lt.1,hb h.2 lt.2⟩
  | all _ ih =>
    simp only [cost,Nat.max_lt] at lt
    exact ⟨fun z => (h.1 z).imp_right fun d => ⟨d,lt.1⟩,ih h.2 lt.2⟩

theorem fits {m t} (h : easy t) (lt : cost t < m) : check m t := by
  induction t with
  | var => trivial
  | arr _ _ _ ih =>
    simp only [cost,Nat.max_lt] at lt
    exact ⟨budget h.1 lt.1,ih h.2 lt.2⟩
  | all _ ih =>
    simp only [cost,Nat.max_lt] at lt
    exact ih h lt.2

theorem condition {n e d} (h : Embeds 0 (T n) n e d) : ¬ easy n :=
  fun g => necessary h (cost n) (fits g (Nat.lt_succ_self _))

theorem both {n e d} (h : Embeds 0 (T n) n e d) :
    (¬ easy n) ∧ ¬ CarrierAmplification.check true n :=
  ⟨condition h,CarrierAmplification.necessary h⟩

theorem exclusion {n : Ty} {c r} (o : n.ok 0)
    (g : easy n ∨ CarrierAmplification.check true n)
    (hc : Has 0 [] c (.arr (T n) n)) (hr : Has 0 [] r (Interaction.recursion n (T a))) :
    ¬ Algebra.Law n c r := by
  intro law
  have k := both (CarrierAmplification.Full.split o hc hr law)
  exact g.elim k.1 k.2

end F17.PositiveRequests
