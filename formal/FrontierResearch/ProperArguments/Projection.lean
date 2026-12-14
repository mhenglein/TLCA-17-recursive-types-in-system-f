import FrontierResearch.ProperArguments.Stream

/-! A single negatively observed set contains, simultaneously,
a failing subset of each prescribed failing row. -/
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

variable {p : Bool}
open ChildChoices (stamp inject Matrix targets source gate entry markAt)

variable {b u : Ty} {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows}

theorem fromSite (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Site (several m) (J (several m) t) b x σ) :
    ∃ u j τ y φ, AtArgument (outer m t) (J (several m) t) u j τ y b 0 σ x ∧
      recorded m t e f u j τ y φ := by
  apply descend a g (D:=id) (ρ:=id) (m:=m) (fun _ _ => rfl) h.refuses
  intro Y l
  apply h.admits
  exact ⟨pack t e f Y,fun v => by
    obtain ⟨i,p⟩ := (disjunction a g m _).mp v
    exact l _ p,.inr (fun _ q => q)⟩

theorem streamTestAt {ambient : Policy} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : recordAt ambient m t e f b k σ x ρ) (Y : Rows) :
    (∃ i, (J m t).holds (Y i)) ↔ ∀ Z, (∀ i, Z (ρ i) = Y i) →
      (interp ambient b (add k (widen m t e f Z) σ)).holds x := by
  constructor
  · rintro ⟨i,c⟩ Z p
    have v := (disjunction a g m Z).mpr ⟨ρ i,by rwa [p]⟩
    rw [widen,fixed v]
    exact h.1
  intro z
  apply Classical.byContradiction
  intro n
  obtain ⟨Z,u,q⟩ := h.2 Y (fun i w => n ⟨i,w⟩)
  exact q (z Z u)

theorem streamTest (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : recorded m t e f b k σ x ρ) (Y : Rows) :
    (∃ i, (J m t).holds (Y i)) ↔ ∀ Z, (∀ i, Z (ρ i) = Y i) →
      (interp (outer m t) b (add k (widen m t e f Z) σ)).holds x :=
  streamTestAt a g h Y

theorem distinctAt {ambient : Policy} (h : recordAt ambient m t e f b k σ x ρ) : Function.Injective ρ := by
  intro i j v
  let Y := fun n => trial (if n = i then 0 else 1)
  obtain ⟨_,u,_⟩ := h.2 Y (fun n p => noLeaf _ _ p _ rfl)
  by_cases eq : j = i
  · exact eq.symm
  have l := u i
  rw [v,u j] at l
  simp [Y,eq] at l
  have w : trial 0 (leaf 1) := l ▸ (show trial 1 (leaf 1) from rfl)
  have : (1:Nat) = 0 := congrArg Prod.fst (show leaf 1 = leaf 0 from w)
  contradiction

theorem distinct (h : recorded m t e f b k σ x ρ) : Function.Injective ρ :=
  distinctAt h

def minimal (U : Test) (x : SetD) :=
  ¬ U.holds x ∧ ∀ y, sub y x → ¬ U.holds y → y = x

end F17.ProperArguments
