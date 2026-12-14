import FrontierResearch.ProperArguments.Spine

/-! The carrier test is recoverable using a fixed list of
set arguments. There is no fixed assignment of candidate tests. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}
variable {r : Frame t}
open ChildChoices (test below)


def greatest (P : (Test → Prop) → Prop) (K : Test → Prop) :=
  P K ∧ ∀ L, P L → extendsMenu L K

def maximum (P : Test → Prop) (U : Test) :=
  P U ∧ ∀ X, P X → le X U

theorem union (h : maximum K U) (x) : U.holds x ↔ ∃ X, K X ∧ X.holds x :=
  ⟨fun p => ⟨U,h.1,p⟩,fun ⟨_,k,l⟩ => h.2 _ k _ l⟩

def plus (K : Test → Prop) (U : Test) : Test → Prop := fun X => K X ∨ X = U

noncomputable def possible (m : Policy) (r : Frame t) (x : SetD) (K : Test → Prop) :=
  checks (menu m K) r base x

theorem fullCriterion (a : Embeds 0 (T t) t e d) (g : Select e d f) (m K) :
    (J (menu m K) t).holds (test t e f) ↔ ∃ X, K X ∧ le X (J m t) := by
  rw [test,TraceSubsets.preserved a g,diagonal]

theorem menuBound (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : possible m r (test t e f) K) : extendsMenu K (outside (J m t)) := by
  intro X v
  apply outsideIff.mpr
  intro p
  exact rejects h ((fullCriterion a g _ _).mpr ⟨X,v,p⟩)

theorem witness (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) :
    ∃ r : Frame t, focused r (test t e f) ∧
      greatest (possible m r (test t e f)) (outside (J m t)) := by
  have h : ¬ (J (menu m (outside (J m t))) t).holds (test t e f) := by
    intro k
    obtain ⟨X,p,u⟩ := (fullCriterion a g _ _).mp k
    exact outsideIff.mp p u
  obtain ⟨r,c,b⟩ := extract h
  exact ⟨r,c,b,fun _ => menuBound a g⟩

noncomputable def read (m : Policy) (r : Frame t) (x S : SetD) :=
  ∀ K, possible m r x K → ¬ K (below S)

theorem exactRead (h : greatest (possible m r x) (outside U)) (S) :
    read m r x S ↔ U.holds S := by
  constructor
  · intro k
    apply Classical.byContradiction
    intro n
    exact k _ h.1 ⟨S,n,fun _ g => g⟩
  intro k K c l
  obtain ⟨w,p,b⟩ := h.2 _ c _ l
  exact p (U.smaller b k)

theorem sameGreatest {P : (Test → Prop) → Prop} (a : greatest P K) (b : greatest P L) :
    K = L := funext fun _ => propext ⟨b.2 _ a.1 _,a.2 _ b.1 _⟩

theorem useOption (h : greatest (possible m r x) (outside U)) :
    ∃ s y τ, Uses r s y ∧ loses (interp (menu m (outside U)) s τ)
      (interp (menu m (plus (outside U) U)) s τ) y := by
  apply changed (fun _ => Or.inl) h.1
  intro k
  exact outsideIff.mp (h.2 _ k U (.inr rfl)) (fun _ p => p)


-- The search over menus can be eliminated. Quantifying over
-- ordinary tests, just as at a type variable, suffices.
def minimum (P : Test → Prop) (U : Test) :=
  P U ∧ ∀ V, P V → le U V

noncomputable def accepts (m : Policy) (r : Frame t) (x : SetD) (V : Test) :=
  possible m r x (outside V)

theorem reverse : extendsMenu (outside V) (outside U) ↔ le U V := by
  constructor
  · intro e S u
    apply Classical.byContradiction
    intro v
    obtain ⟨y,b,k⟩ := e (below S) ⟨S,v,fun _ h => h⟩
    exact b (U.smaller k u)
  rintro e X ⟨S,b,k⟩
  exact ⟨S,fun h => b (e _ h),k⟩

theorem leastSolution (h : greatest (possible m r x) (outside U)) :
    minimum (accepts m r x) U :=
  ⟨h.1,fun _ k => reverse.mp (h.2 _ k)⟩

theorem intersection (h : minimum K U) (S) :
    U.holds S ↔ ∀ V, K V → V.holds S :=
  ⟨fun u _ k => h.2 _ k _ u,fun w => w U h.1⟩

theorem allFrames (a : Embeds 0 (T t) t e d) (g : Select e d f) (m V) :
    (∃ r : Frame t, focused r (test t e f) ∧ accepts m r (test t e f) V) ↔ le (J m t) V := by
  constructor
  · rintro ⟨_,_,h⟩
    exact reverse.mp (menuBound a g h)
  intro b
  apply extract
  intro h
  obtain ⟨X,p,k⟩ := (fullCriterion a g _ _).mp h
  exact outsideIff.mp p (fun _ w => b _ (k _ w))

end F17.ProperArguments
