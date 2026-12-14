import FrontierResearch.LimitChoices.Chain

/-! A full step forces the selected branch to stay inside the
carrier. An iterator can use a branch outside the carrier. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can initial ap cb closedAp)
open ArbitraryCarrier (recCut iterCut iterator iterLaw)
open CarrierAmplification (closedRequest free)
open PredicateChoices (F term)
open FiniteSpecialisation.Relative (a)

structure Setting (W : Policy) (n b : Ty) (c r : Tm) (m : Nat) : Prop where
  ok : n.ok 0
  legal : b.ok 0
  slots : options W b
  narrow : CarrierAmplification.menu W c r
  openAt : ∀ q, W (other n) q
  constructorTyped : Has 0 [] c (.arr (F m n) n)

variable {W : Policy} {n b : Ty} {c r : Tm} {m : Nat} {z : Nat → D}

def J (W : Policy) (n : Ty) := interp W n initial
def result (n c b z) := limit (raw n c) b z

theorem resultGood (n c b z) : Closed (result n c b z) :=
  Height.limitClosed (good (closedRaw _ _) _ _)

theorem approximations (s : Setting W n b c r m) (h : ∀ i, Closed (z i)) (i) :
    (J W n).holds (seq (raw n c) b z i) :=
  stages s.legal s.slots (free s.narrow) (closedRaw _ _)
    (term _ s.narrow s.openAt (fun _ u => u.2.2.1) s.constructorTyped) h _

theorem fails (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (h : ∀ i, Closed (z i)) (bad : ∀ i, ¬ (J W n).holds (z i)) :
    ¬ (J W n).holds (result n c b z) := by
  intro p
  let w := result n c b z
  have eq : make (raw n c) b z w = w := equation (closedRaw _ _) _ _
  have u : ArbitraryCarrier.carrier W n (make (raw n c) b z w) :=
    eq.symm ▸ (show ArbitraryCarrier.carrier W n w from ⟨resultGood _ _ _ _,p⟩)
  have cr := term n s.narrow s.openAt (fun _ v => v.2.2.2) t
  obtain ⟨q,v,i⟩ := recCut s.ok law cr (s.openAt _) (closedRequest _ _ _) u
  have l := listClosed (resultGood n c b z) h
  obtain ⟨k,g⟩ := (shape s.legal s.slots (free s.narrow) l _ _ _).mp v.shape
  cases k with
  | zero => exact v.omits ((congrArg q.holds eq).mpr g)
  | succ j => exact bad j (i _ ⟨h j,g⟩).2

theorem escapes (s : Setting W n b c r m)
    (t : Has 0 [] r (iterator n (F m a))) (law : iterLaw n c r)
    (h : ∀ i, Closed (z i)) (p : (J W n).holds (result n c b z)) :
    ∃ q, W n q ∧ ¬ q.holds (result n c b z) ∧ input W m q
      (trial b (list z (result n c b z))) ∧ ∃ i, q.holds (z i) := by
  let w := result n c b z
  have eq : make (raw n c) b z w = w := equation (closedRaw _ _) _ _
  have u : ArbitraryCarrier.carrier W n (make (raw n c) b z w) :=
    eq.symm ▸ (show ArbitraryCarrier.carrier W n w from ⟨resultGood _ _ _ _,p⟩)
  have cr := term n s.narrow s.openAt (fun _ v => v.2.2.2) t
  obtain ⟨q,v⟩ := iterCut s.ok law cr (s.openAt _) (closedRequest _ _ _) u
  have l := listClosed (resultGood n c b z) h
  obtain ⟨k,g⟩ := (shape s.legal s.slots (free s.narrow) l _ _ _).mp v.shape
  have y : ¬ q.holds w := fun a => v.omits ((congrArg q.holds eq).mpr a)
  have p' : input W m q (trial b (list z w)) :=
    (shape s.legal s.slots (free s.narrow) l _ _ _).mpr ⟨k,show q.holds _ from g⟩
  refine ⟨q,v.allowed,y,p',?_⟩
  cases k with
  | zero => exact False.elim (y g)
  | succ j => exact ⟨j,g⟩

end F17.LimitChoices
