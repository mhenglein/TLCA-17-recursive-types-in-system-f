import FrontierResearch.ChildChoices.Selection

/-! A relation fails the new test precisely if it has a total
choice carrying every failing set to another failing set. -/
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
variable {B C : Matrix} {r : Node → Node}


def below (S : SetD) : Test where
  holds x := sub x S
  empty _ := False.elim
  smaller h g := fun _ u => g _ (h _ u)

def reflects (U : Test) (r : Node → Node) :=
  ∀ S, U.holds (pushSet r S) → U.holds S

theorem unsupported : ¬ supports U (outside U) r ↔ reflects U r := by
  constructor
  · intro h S e
    apply Classical.byContradiction
    intro a
    apply h
    refine ⟨below S,⟨S,a,fun _ p => p⟩,fun x k => U.smaller ?_ e⟩
    rintro _ ⟨i,v,rfl⟩
    exact ⟨i,k _ v,rfl⟩
  rintro h ⟨X,⟨S,a,p⟩,w⟩
  exact a (h _ (w _ p))

theorem failIff :
    ¬ (J (narrow m t) (T t)).holds (input t B) ↔
      ∃ r, picks B r ∧ reflects (J m t) r := by
  rw [narrow,iffPicks]
  constructor
  · intro h
    obtain ⟨r,k⟩ := Classical.not_forall.mp h
    obtain ⟨p,a⟩ := Classical.not_imp.mp k
    exact ⟨r,p,unsupported.mp a⟩
  rintro ⟨r,p,a⟩ h
  exact unsupported.mpr a (h r p)

theorem yes (m t B) : (J (openAll m) (T t)).holds (input t B) := by
  apply sufficient
  intro r _
  refine ⟨least,trivial,fun S h => (J m t).smaller ?_ (J m t).empty⟩
  rintro _ ⟨i,p,rfl⟩;exact False.elim (h i p)

theorem no (m t) : ¬ (J (narrow m t) (T t)).holds (input t diag) := by
  refine failIff.mpr ⟨id,fun _ => rfl,fun S h => (J m t).smaller ?_ h⟩
  exact fun i p => ⟨i,p,rfl⟩

theorem passMissing (m t) (a : ¬ active B x) :
    (J (narrow m t) (T t)).holds (input t B) := by
  apply sufficient
  intro r p;exact False.elim (a ⟨_,p x⟩)

theorem reflectAt (b : Embeds 0 (T t) t e d) (g : Select e d f) (m B) :
    ¬ (J (narrow m t) t).holds (thin e f (input t B)) ↔
      ∃ r, picks B r ∧ reflects (J m t) r := by
  rw [TraceSubsets.preserved b g,failIff]

theorem actualAt (a : Embeds 0 (T t) t e d) (m B) :
    ¬ (J (narrow m t) t).holds (call (closed e) (input t B)) ↔
      ∃ r, picks B r ∧ reflects (J m t) r := by
  rw [← failIff]
  apply not_congr;constructor
  · intro h
    have k := program a.decode _ _ h
    rwa [inverse a] at k
  exact program a.code _ _

end F17.ChildChoices
