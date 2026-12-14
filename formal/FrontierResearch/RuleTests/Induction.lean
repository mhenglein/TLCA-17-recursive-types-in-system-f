import FrontierResearch.RuleTests.States

/-! The identity in the full equation checks the external values.
The recursive call excludes an entire set of underivable children. -/
namespace F17.RuleTests
open Pure.Model Diagonal
open Tags (ap initial closedAp Can)
open CarrierAmplification (menu free wide closedRequest)
open FiniteSpecialisation.Relative (T a)
open Interaction (recursion)

structure Programs (n : Ty) (c r : Tm) : Prop where
  ok : n.ok 0
  ctor : Has 0 [] c (.arr (T n) n)
  recursor : Has 0 [] r (recursion n (T a))
  law : Algebra.Law n c r

def carrier (W n) := holds W n initial
def accepts (W n c b) (s) := carrier W n (ap (states n c b) s)

variable {n b : Ty} {W : Policy} {R : Table} {c r : Tm}

theorem closedUnder (o : b.ok 0) (m : encodes W b R) (u : ∀ q, W vv q)
    (hc : holds W (.arr (T n) n) initial (raw n c)) :
    stable R (carrier W n) (accepts W n c b) := by
  intro s h e
  unfold accepts carrier
  rw [atState _ _ _ h]
  apply hc _ (show Closed (payload b (states n c b) s) from closedRequest _ _ _)
  exact (shape o m u (closed _ _ _) h _ _).mpr e

/-- A direct elimination principle, for every closed set of states L. -/
theorem induct (p : Programs n c r) (o : b.ok 0) (m : encodes W b R)
    (u : ∀ q, W vv q) (v : ∀ q, W (other n) q)
    (hr : holds W (recursion n (T a)) initial (raw n r))
    {L} (f : stable R (carrier W n) L) :
    allOf (accepts W n c b) L := by
  intro s h k
  apply Classical.byContradiction
  intro no
  let g := states n c b
  let outside (x : D) := ∃ t, Closed t ∧ ¬ L t ∧ x = payload b g t
  have a1 : outside (payload b g s) := ⟨s,h,no,rfl⟩
  unfold accepts carrier at k
  rw [atState _ _ _ h] at k
  obtain ⟨x,q,cut⟩ := ExactStep.extract (S := outside) p.ok p.law hr (v _)
    (show Closed (payload b g s) from closedRequest _ _ _) a1 k
  obtain ⟨t,d,no',eq⟩ := cut.chosen
  subst x
  have sh := (shape o m u (closed n c b) d a _).mp cut.shape
  obtain ⟨N,E,rule,children,values⟩ := sh
  apply no'
  apply f t d
  refine ⟨N,E,rule,?_,?_⟩
  · intro y cy ny
    apply Classical.byContradiction
    intro z
    have pass : q.holds (ap (states n c b) y) := children _ cy ny
    rw [atState _ _ _ cy] at pass
    exact cut.omits p.ok p.law (show Closed (payload b g y) from closedRequest _ _ _)
      ⟨y,cy,z,rfl⟩ pass
  · exact fun y cy ey => cut.inside _ cy (values _ cy ey)

theorem characterization (p : Programs n c r) (o : b.ok 0) (m : encodes W b R)
    (u : menu W c r) (v : ∀ q, W (other n) q) {s} (h : Closed s) :
    accepts W n c b s ↔ least R (carrier W n) s := by
  have hc := PredicateChoices.term n u v (fun _ w => w.2.2.1) p.ctor
  have hr := PredicateChoices.term n u v (fun _ w => w.2.2.2) p.recursor
  exact ⟨fun z _ f => induct p o m (free u) v hr f _ h z,
    fun z => z _ (closedUnder o m (free u) hc)⟩

def policy (b : Ty) (R : Table) : Policy := fun t q =>
  t = b → ∃ s N E, R s N E ∧ q = message s N E

theorem codes (R b) : encodes (policy b R) b R :=
  fun _ => ⟨fun h => h rfl,fun h _ => h⟩

theorem available (n c r) : ∃ b, wide c r b ∧ b ≠ other n ∧ b ≠ n := by
  let l := max (max (Probes.width n) (Probes.width (other n)))
    (max (Probes.limit c) (Probes.limit r))
  have k : Probes.spare l 0 ∈ Probes.supply l 0 := by simp [Probes.supply]
  obtain ⟨o,r,h⟩ := Probes.fresh k
  refine ⟨_,⟨o,r,?_,?_⟩,?_,?_⟩
  · unfold l at *; omega
  · unfold l at *; omega
  · intro e; rw [e] at h; unfold l at h; omega
  · intro e; rw [e] at h; unfold l at h; omega

theorem allows (w : wide c r b) (R) : menu (policy b R) c r :=
  fun _ u _ e => False.elim (u (e.symm ▸ w))

theorem atOther (d : b ≠ other n) (R) : ∀ q, policy b R (other n) q :=
  fun _ e => False.elim (d e.symm)

theorem universal (p : Programs n c r) :
    ∃ b, wide c r b ∧ b ≠ other n ∧ b ≠ n ∧
      Closed (states n c b) ∧ Closed (recover n r) ∧
      (∀ s, Closed s → ap (recover n r) (ap (states n c b) s) = s) ∧
      ∀ R s, Closed s →
        (accepts (policy b R) n c b s ↔ least R (carrier (policy b R) n) s) := by
  obtain ⟨i,w,d,z⟩ := available n c r
  exact ⟨i,w,d,z,closed _ _ _,recoverClosed _ _,fun _ h => sectionAt p.ok p.law i h,
    fun R _ h => characterization p w.1 (codes _ _) (allows w R) (atOther d R) h⟩

end F17.RuleTests
