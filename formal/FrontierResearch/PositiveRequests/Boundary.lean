import FrontierResearch.PositiveRequests.Spine

/-! Positive tests of a continuation split at arbitrary T.
Use the existing C033 palette and handler probe at H(T), then allow
one fresh choice of any successfully encoded probe at T. -/
namespace F17.PositiveRequests
open Pure.Model Diagonal Probes CarrierAmplification
open FiniteSpecialisation.Relative
open Tags (Can ap bot cb cp initial closedAp count)
open Joins (small options palette probe)

def policy (b : Ty) (is l : List Ty) : Policy :=
  fun t q => (t = b → ∃ i ∈ is, q.holds (code i)) ∧ (t ∈ is → options l q)

structure Setup (e d : Tm) (n b : Ty) (is l : List Ty) : Prop where
  ok : wide e d b
  privateTags : ∀ i ∈ is, wide e d i
  separate : b ∉ is
  unique : is.Nodup
  enough : count n < is.length
  legal : ∀ j ∈ l, j.ok 0
  distinct : l.Nodup

variable {e d : Tm} {n b i : Ty} {is l : List Ty}

theorem prepare (e d n m) :
    ∃ b is l, Setup e d n b is l ∧ l.length = m+1 := by
  obtain ⟨b,hb⟩ := CarrierAmplification.fresh e d
  refine ⟨b,supply (width b) (count n),supply 0 m,?_,size _ _⟩
  refine ⟨hb,?_,fun g => Nat.lt_irrefl _ (Probes.fresh g).2.2,Probes.distinct _ _,
    by rw [size]; omega,fun _ j => (Probes.fresh j).1,Probes.distinct _ _⟩
  intro i v
  obtain ⟨o,r,z⟩ := Probes.fresh v
  exact ⟨o,r,Nat.lt_trans hb.2.2.1 z,Nat.lt_trans hb.2.2.2 z⟩

namespace Setup
variable (s : Setup e d n b is l)
include s

theorem available : menu (policy b is l) e d := by
  intro t v q
  exact ⟨fun eq => False.elim (v (eq.symm ▸ s.ok)),fun m => False.elim (v (s.privateTags _ m))⟩

theorem select : chooses (policy b is l) b (fun j => j ∈ is) :=
  ⟨fun _ h => h.1 rfl,fun j h => ⟨fun _ => ⟨j,h,Or.inr rfl⟩,fun m => False.elim (s.separate m)⟩⟩

theorem allTop (t) : policy b is l t top := by
  have p : is ≠ [] := fun z => by have := s.enough; rw [z,List.length_nil] at this; omega
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ p
  exact ⟨fun _ => ⟨i,m,trivial⟩,fun _ => .inr (.inl rfl)⟩

theorem exactAt (h : i ∈ is) (q) : policy b is l i q ↔ options l q :=
  ⟨fun p => p.2 h,fun p => ⟨fun eq => False.elim (s.separate (eq ▸ h)),fun _ => p⟩⟩

theorem fewer (h : i ∈ is) : menu (small (policy b is l) i l) e d :=
  fun t z q => ⟨s.available t z q,fun eq => False.elim (z (eq.symm ▸ s.privateTags i h))⟩

theorem pick (h : i ∈ is) : chooses (small (policy b is l) i l) b (fun j => j ∈ is) :=
  ⟨fun _ k => s.select.1 _ k.1,
    fun j m => ⟨s.select.2 j m,fun eq => False.elim (s.separate (eq.symm ▸ h))⟩⟩

end Setup

def body (n : Ty) :=
  Ty.arr (.arr a ((n.liftAt 0).liftAt 0)) (.arr (.arr a (.var 1)) (.arr (P a) (.var 1)))

def trial (e n l i) := ap (raw I e) (probe (body n) l i)
theorem trialClosed (e n l i) : Closed (trial e n l i) := closedAp (closedRaw _ _) _

variable (h : Embeds 0 (T n) n e d) (s : Setup e d n b is l)
include h s

theorem denied (v : i ∈ is) : ¬ holds (policy b is l) n initial (trial e n l i) := by
  intro k
  have t := (reflect h s.available (Joins.probeClosed (body n) l i)).mp k
  exact Joins.unseen (u := body n) rfl (s.privateTags _ v).1
    ((s.exactAt v palette).2 (.inl rfl)) t (Joins.sees _ _ _)

theorem allowed (v : i ∈ is) : holds (small (policy b is l) i l) n initial (trial e n l i) := by
  apply (reflect h (s.fewer v) (Joins.probeClosed (body n) l i)).mpr
  exact Joins.accepts (u := body n) (fun t => ⟨s.allTop t,fun _ => .inl rfl⟩)
    s.legal rfl (fun _ k => k.2 rfl)

theorem contradictionAt (g : check l.length n) : False := by
  let y := choose e b (trial e n l)
  have truth : holds (policy b is l) n initial y := by
    apply transfer s.distinct g s.unique s.enough (fun _ v => s.exactAt v)
    intro i v
    exact (anyPass h s.ok (s.fewer v) (s.pick v) (trialClosed _ _ _)).mpr
      ⟨i,v,allowed h s v⟩
  obtain ⟨i,v,k⟩ := (anyPass h s.ok s.available s.select (trialClosed e n l)).mp truth
  exact denied h s v k

omit s in
theorem necessary (m) : ¬ check (m+1) n := by
  obtain ⟨b,is,l,u,w⟩ := prepare e d n m
  exact fun g => contradictionAt h u (w.symm ▸ g)

end F17.PositiveRequests
