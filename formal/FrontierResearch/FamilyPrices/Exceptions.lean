import FrontierResearch.FamilyPrices.Depth
import FrontierResearch.FamilyPrices.Count

/-! Bounded sharing can occur at only finitely many depths. The exceptional depths are independent of the entire unpriced web and of every choice of traces. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open TraceRelabeling (require ask skip nextNode)
open FiniteSpecialisation.Relative (T)
variable {t : Ty} {e d : Tm}

open TraceRelabeling (forest)

def ranks (e d : Tm) (p : Pay forest) (m : Nat) :=
  ∀ n a, Level forest e d true n a → (p a 0 ↔ n ≤ m)

theorem unique (h : Covered t e d) {p m n}
    (x : ranks e d p m) (y : ranks e d p n) : m = n := by
  obtain ⟨a,u⟩ := h.paid m
  obtain ⟨b,v⟩ := h.paid n
  exact Nat.le_antisymm ((y _ _ u).mp ((x _ _ u).mpr (Nat.le_refl m)))
    ((x _ _ v).mp ((y _ _ v).mpr (Nat.le_refl n)))

open Classical in
noncomputable def index (e d : Tm) (p : Pay forest) :=
  if v : ∃ m, ranks e d p m then Classical.choose v else 0

noncomputable def exceptions (t : Ty) (e d : Tm) (k : Nat) :=
  (book forest k t).map (fun f => index e d (f (blank forest k)))

theorem outside (h : Covered t e d) {k m} {b : W.D}
    (u : Level W e d false m b) (v : m ∉ exceptions t e d k) : Large W k t b := by
  apply locate
  intro no
  obtain ⟨f,i,z⟩ := finite forest W k t (fun _ => false) b no
  have y : ranks e d (f (blank forest k)) m := by
    rw [z]
    intro n a g
    exact (order h g u (init forest W) 0).trans (and_iff_left rfl)
  apply v
  apply List.mem_map.mpr
  refine ⟨f,i,?_⟩
  rw [index,dif_pos (show ∃ j, ranks e d (f (blank forest k)) j from ⟨m,y⟩)]
  exact unique h (Classical.choose_spec _) y

theorem uniform (h : Covered t e d) (k : Nat) :
    ∃ l : List Nat, l.length = (book forest k t).length ∧ ∀ m, m ∉ l →
      ∀ (W : Web) b, Level W e d false m b → Large W k t b :=
  ⟨exceptions t e d k,List.length_map _,fun _ v _ _ u => outside h u v⟩

theorem eventually (h : Covered t e d) (k : Nat) :
    ∃ n, ∀ m, n ≤ m → ∀ (W : Web) b, Level W e d false m b → Large W k t b := by
  obtain ⟨l,_,v⟩ := uniform h k
  have high (z : List Nat) : ∃ n, ∀ m, n ≤ m → m ∉ z := by
    induction z with
    | nil => exact ⟨0,by simp⟩
    | cons j z ih =>
      obtain ⟨n,s⟩ := ih
      exact ⟨j+1+n,fun m e a => (List.mem_cons.mp a).elim
        (fun _ => by omega) (s m (by omega))⟩
  obtain ⟨n,u⟩ := high l
  exact ⟨n,fun m g => v m (u m g)⟩

theorem repeated (h : Covered t e d) (k : Nat) :
    ∃ n, ∀ m, n ≤ m → ∀ (W : Web) (f : W.D → W.D), (∀ p, trace W e d p (f p)) →
      ∀ z, Large W k t (same W f 0 z m) := by
  obtain ⟨n,v⟩ := eventually h k
  exact ⟨n,fun m u W f g z => v m u W _ (levels g (by simp) z m)⟩

end F17.FamilyPrices
