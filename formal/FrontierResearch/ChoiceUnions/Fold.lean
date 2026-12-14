import FrontierResearch.ChoiceUnions.Union

/-! Any family of positive fold inputs which agree at the
leaves. A potential conclusion at the current world is
recorded by a finite sublist of the results. -/
namespace F17.ChoiceUnions
open SwappedModels (add front next head tail)
open ExactResources (Web Bag bag single listRep Pred Value Env tag val table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB
  fits fitsOne fitsEmpty provides present supports presentSupports provided offer presented offerSupport)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y nextNode skip ask require)

variable {w : Web} {R A B : Type} [Cost R]

variable {I : Type}

structure Family (I : Type) (w : Web) where
  act : I → Tree w.D → Tree w.D
  positive : ∀ m {i P Q}, fromHere i P Q → fromHere i (act m P) (act m Q)
  agree : ∀ m n P t p, act m P (some t) p → act n P (some t) p

variable (f : Family I w)

def triggers (m : I) (P : Tree w.D) (i : World) (h : w.D) :=
  fits (f.act m P i) (w.tm.arg h)

def closedAt (m : I) (q : w.D) (P : Tree w.D) (i : World) :=
  ∀ h, member h (w.tm.arg q) → triggers f m P i h → P i (w.tm.result h)

def consumes (m : I) (q : w.D) (P : Tree w.D) :=
  arr w (arr w (f.act m P) P) P none q

theorem reading (m q P) : consumes f m q P ↔
    ∀ i, (∀ j, reaches i j → closedAt f m q P j) → P i (w.tm.result q) := by
  constructor
  · intro t i a
    exact t i (below _) ((fitsMembers _ _).mpr fun h e j b z => a j b h e z)
  intro t i _ a
  exact t i (fun j b h e z => (fitsMembers _ _).mp a h e j b z)

theorem rises (m) {i P Q} (u : fromHere i P Q) {h}
    (a : triggers f m P i h) : triggers f m Q i h :=
  included (f.positive m u i (here _)) a

def Candidates (q : w.D) (i : World) (l : List w.D) (P : Tree w.D) :=
  persistent P ∧ (∀ h ∈ l, P i (w.tm.result h)) ∧
    ∀ j, reaches i j → j ≠ i → ∀ m, closedAt f m q P j

def least (q : w.D) (i : World) (l : List w.D) : Tree w.D :=
  fun j p => ∀ P, Candidates f q i l P → P j p

theorem minimum (q i l) : Candidates f q i l (least f q i l) := by
  refine ⟨?_,?_,?_⟩
  · intro j k o x h P e;exact e.1 o x (h P e)
  · intro h e P b;exact b.2.1 h e
  intro j o e m h a s P b
  exact b.2.2 j o e m h a (rises f m (P := least f q i l)
    (fun _ _ _ t => t P b) s)

noncomputable def selected (w : Web) (q : w.D) (i) (P : Tree w.D) := by
  classical
  exact (BinderPrices.members (w.tm.arg q)).filter (fun h => decide (P i (w.tm.result h)))

theorem chosen {q : w.D} {P i h} (a : member h (w.tm.arg q)) (b : P i (w.tm.result h)) :
    h ∈ selected w q i P := by
  classical
  obtain ⟨l,e,j⟩ := a
  have o := (ExactResources.bagEq.mp (e.trans (BinderPrices.represents _).symm)).mem_iff.mp j
  simp [selected,o,b]

theorem selectOk {q : w.D} {P : Tree w.D} {i} {m} (a : persistent P)
    (b : ∀ j, reaches i j → closedAt f m q P j) :
    Candidates f q i (selected w q i P) P := by
  classical
  refine ⟨a,?_,?_⟩
  · intro h e
    simp only [selected,List.mem_filter,decide_eq_true_eq] at e
    exact e.2
  intro j o v n h t s
  cases j with
  | none => exact False.elim (v ((o.elim id id).symm))
  | some j => exact b _ o h t (included (f.agree n m P j) s)

end F17.ChoiceUnions
