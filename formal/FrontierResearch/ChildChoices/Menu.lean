import FrontierResearch.ChildChoices.Copy

/-! A completely independent copy of the original interpretation
survives every choice of menu on a full set of odd markers. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)

variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}

def menu (m : Policy) (K : Test → Prop) : Policy where
  permits L V := m.permits (low L) V ∧ (full L → K V)
  all V := ⟨m.all V,fun h => False.elim (h (leaf 0))⟩

def outside (U X : Test) := ∃ S, ¬ U.holds S ∧ X.holds S
noncomputable def narrow (m t) := menu m (outside (J m t))
def openAll (m) := menu m (fun _ => True)

def markers (S : SetD) : SetL := fun n => ∃ x, S x ∧ n = markAt x
def every : SetD := fun _ => True

theorem mark {S} : markers S (markAt x) ↔ S x := by
  constructor
  · rintro ⟨y,h,e⟩;rwa [markEq e]
  exact fun h => ⟨x,h,rfl⟩

theorem lower (S) : low (markers S) = nothing _ := by
  funext n;apply propext
  constructor
  · rintro ⟨x,_,r⟩;unfold markAt at r;omega
  exact False.elim

theorem permits {S} (h : (∀ x, S x) → K X) (m) :
    (menu m K).permits (markers S) X := by
  refine ⟨by rw [lower];exact m.all _,fun p => h (fun _ => mark.mp (p _))⟩

theorem independent (m K t σ x) :
    (interp (menu m K) t σ).holds (up t x) ↔ (interp m t σ).holds x := by
  induction t generalizing σ x with
  | var i =>
    have h : up (.var i) x = x := by
      funext z;simp [up,pushSet,copy,rename]
    rw [h,interp,interp]
  | arr a b i j =>
    rw [interp,interp]
    constructor
    · intro h u g
      have v := h _ ((i σ _).mpr g)
      rw [applyCopy,pull] at v
      exact (j σ _).mp v
    intro h y g
    rw [applyCopy,j]
    have v : sub (up a (fun z => y (copy a z))) y := by
      rintro _ ⟨z,p,rfl⟩
      exact p
    exact h _ ((i _ _).mp ((interp _ _ _).smaller v g))
  | all a i =>
    rw [interp,interp]
    constructor
    · intro h L X g
      have a : (menu m K).permits (plain L) X :=
        ⟨by rwa [plainLow],fun p => False.elim (noMark L _ (p (leaf 0)))⟩
      have w := h _ _ a
      rw [typeCopy,plainLow] at w
      exact (i _ _).mp w
    intro h L X g
    rw [typeCopy,i]
    exact h _ _ g.1

end F17.ChildChoices
