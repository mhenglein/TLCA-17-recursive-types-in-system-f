import FrontierResearch.LimitChoices.Iteration

/-! The membership test on the resulting limits has the same
graph-reduction degree as the original membership test. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can initial ap absD closedAp closedAbs constFin finAp bot cb eval)
open Tags.Boundary (finId)
open PredicateChoices (F subset)
open FiniteSpecialisation.Relative (a)
open CarrierAmplification (closedRequest free)
open ArbitraryCarrier (recCut)

def probe (n c b z u) := result n c b (list z u)
def payload (n c b z u) := trial b (list (list z u) (probe n c b z u))

theorem nodeFin {x} (f : Tags.Fin x) (z : Nat → D) :
    Tags.Fin (fun u => branch (list (list z u) (x u))) := by
  rintro u a ⟨i,k,t⟩
  match i with
  | 0 =>
    obtain ⟨l,p,r⟩ := f u _ t
    exact ⟨l,p,fun y d => ⟨0,k,r y d⟩⟩
  | 1 =>
    obtain ⟨l,p,r⟩ := finId u _ t
    exact ⟨l,p,fun y d => ⟨1,k,r y d⟩⟩
  | i+2 => exact ⟨[],by simp [Fits],fun _ _ => ⟨i+2,k,t⟩⟩

theorem trialFin {x} (f : Tags.Fin x) (b z) :
    Tags.Fin (fun u => trial b (list (list z u) (x u))) := by
  intro u a
  exact finAp (finAp (finAp (constFin _) (nodeFin f z)) (constFin _)) (constFin _)
    u (cod (cod a))

theorem approximantFin (n c b z i) :
    Tags.Fin (fun u => seq (raw n c) b (list z u) i) := by
  induction i with
  | zero => exact constFin bot
  | succ i ih =>
    simp only [finite (closedRaw _ _)]
    exact finAp (constFin _) (trialFin ih b z)

theorem probeFin (n c b z) : Tags.Fin (probe n c b z) := by
  rintro u a ⟨i,t⟩
  obtain ⟨l,p,r⟩ := approximantFin n c b z i u a t
  exact ⟨l,p,fun y d => ⟨i,r y d⟩⟩

theorem payloadFin (n c b z) : Tags.Fin (payload n c b z) :=
  trialFin (probeFin _ _ _ _) _ _

theorem equationAt (n c b z u) :
    ap (raw n c) (payload n c b z u) = probe n c b z u :=
  equation (closedRaw _ _) _ _

variable {W : Policy} {n b : Ty} {c r : Tm} {m : Nat} {z : Nat → D}

theorem iffAt (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (h : ∀ i, Closed (z i)) (bad : ∀ i, ¬ (J W n).holds (z i))
    {u} (cu : Closed u) :
    (J W n).holds (probe n c b z u) ↔ (J W n).holds u := by
  rw [← equationAt]
  have g := listClosed (resultGood n c b (list z u)) (listClosed cu h)
  constructor
  · intro p
    have cr := PredicateChoices.term n s.narrow s.openAt (fun _ v => v.2.2.2) t
    obtain ⟨q,v,i⟩ := recCut s.ok law cr (s.openAt _)
      (show Closed (payload n c b z u) from closedRequest _ _ _) ⟨closedAp (closedRaw _ _) _,p⟩
    obtain ⟨k,y⟩ := (shape s.legal s.slots (free s.narrow) g _ _ _).mp v.shape
    match k with
    | 0 => exact False.elim (v.omits ((congrArg q.holds (equationAt n c b z u)).mpr y))
    | 1 => exact (i _ ⟨cu,y⟩).2
    | j+2 => exact False.elim (bad j (i _ ⟨h j,y⟩).2)
  intro p
  have e := PredicateChoices.term n s.narrow s.openAt (fun _ v => v.2.2.1) s.constructorTyped
  exact e _ (closedRequest _ _ _) ((shape s.legal s.slots (free s.narrow) g _ _ _).mpr ⟨1,p⟩)

def approximable (W : Policy) (n : Ty) (x : D) :=
  ∃ g, Closed g ∧ x = Height.limit g ∧ (∀ i, (J W n).holds (Height.chain g i))

def reduces (P Q : D → Prop) :=
  ∃ f, Closed f ∧ ∀ x, Closed x → (P x ↔ Q (ap f x))

theorem compression (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Can) (loose : ∀ i, ¬ subset (L i) (J W n)) :
    ∃ f, Closed f ∧ ∀ u, Closed u →
      (∀ i, input W m (L i) (ap f u)) ∧
      approximable W n (ap (raw n c) (ap f u)) ∧
      ((J W n).holds (ap (raw n c) (ap f u)) ↔ (J W n).holds u) := by
  have existsZ (i) : ∃ x, Closed x ∧ (L i).holds x ∧ ¬ (J W n).holds x := by
    apply Classical.byContradiction
    intro no
    exact loose i fun x cx px => Classical.byContradiction fun b => no ⟨x,cx,px,b⟩
  let z := fun i => Classical.choose (existsZ i)
  have hz (i) := Classical.choose_spec (existsZ i)
  have h (i) : Closed (z i) := (hz i).1
  refine ⟨absD (payload n c b z),closedAbs (payloadFin _ _ _ _) (fun _ _ =>
    closedRequest _ _ _),?_⟩
  intro u cu
  rw [eval (payloadFin _ _ _ _) cu,equationAt]
  have g := listClosed (resultGood n c b (list z u)) (listClosed cu h)
  refine ⟨?_,⟨_,good (closedRaw n c) b (list z u),rfl,approximations s (listClosed cu h)⟩,
    iffAt s t law h (fun i => (hz i).2.2) cu⟩
  intro i
  apply (shape s.legal s.slots (free s.narrow) g _ _ _).mpr
  exact ⟨i+2,(hz i).2.1⟩

/-- On the restricted inputs, any additional test that fills the gap
already receives a graph reduction from the whole carrier. -/
theorem residual (s : Setting W n b c r m)
    (t : Has 0 [] r (Interaction.recursion n (F m a))) (law : Algebra.Law n c r)
    (L : Nat → Can) (loose : ∀ i, ¬ subset (L i) (J W n)) (K : D → Prop)
    (detect : ∀ p, Closed p → (∀ i, input W m (L i) p) →
      approximable W n (ap (raw n c) p) →
      ((J W n).holds (ap (raw n c) p) ↔ K (ap (raw n c) p))) :
    reduces (J W n).holds K := by
  obtain ⟨f,cf,h⟩ := compression s t law L loose
  have g := finAp (constFin (raw n c)) (finAp (constFin f) finId)
  refine ⟨_,closedAbs g (fun _ _ => closedAp (closedRaw _ _) _),?_⟩
  intro u cu
  rw [eval g cu]
  obtain ⟨x,y,z⟩ := h u cu
  exact z.symm.trans (detect _ (closedAp cf _) x y)

end F17.LimitChoices
