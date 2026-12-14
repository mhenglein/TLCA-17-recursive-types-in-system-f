import FrontierResearch.ProperArguments.Address

/-! A free variable given the whole test makes a single
fixed negative occurrence sufficient. This limits descent. -/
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

def simple : Ty := .arr (.var 0) (.var 1)
def body : Ty := .arr simple (.var 2)
def misses (z : SetD) (h : ∃ i, z i) : Test where
  holds x := ¬ sub z x
  empty k := k _ h.choose_spec
  smaller k a b := a (fun i p => k i (b i p))

noncomputable def mirror : SetD := fun w => ∃ z, w = ask forest z z
noncomputable def omitIdentity := misses mirror ⟨_,leaf 0,rfl⟩
noncomputable def given (U : Test) := front U (front omitIdentity base)

theorem copiedAt (x) : call mirror x = x := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨_,h⟩,p⟩
    obtain ⟨rfl,rfl⟩ := codeEq forest.tm h
    exact (fitsOne _ _).mp p
  exact fun h => ⟨_,⟨_,rfl⟩,(fitsOne _ _).mpr h⟩

theorem asksAll (z) : sub z (needs mirror) := by
  have a := trimmed mirror z
  rw [copiedAt,copiedAt] at a
  exact fun w h => (show trim mirror z w from a.symm ▸ h).2

theorem same (l : Policy) : (interp l simple (front X (given U))).holds mirror ↔ le X U := by
  change (∀ y, X.holds y → U.holds (call mirror y)) ↔ _
  simp only [copiedAt,le]

theorem response (l : Policy) :
    (interp l body (front X (given U))).holds mirror ↔ ¬ le X U := by
  change (∀ y, (interp l simple (front X (given U))).holds y → ¬ sub mirror (call mirror y)) ↔ _
  simp only [copiedAt]
  exact ⟨fun h v => h _ ((same l).mpr v) (fun _ p => p),
    fun h _ a k => h ((same l).mp ((interp _ _ _).smaller k a))⟩

theorem imitate (m U) :
    Site m U body mirror (given U) ∧
    AtArgument (menu m (outside U)) U simple 0 (given U) mirror body 0 (given U) mirror := by
  refine ⟨⟨fun _ p => (response _).mpr (outsideIff.mp p),
    fun h => (response _).mp h (fun _ u => u)⟩,.now (asksAll _) ?_⟩
  rw [copiedAt]
  exact fun h => h (fun _ p => p)

theorem imitateChange {Y : Rows} (n : ¬ U.holds (pack t e f Y)) (l : Policy) :
    Guided l (pack t e f Y) 0 false simple [false]
      (front (enlarge U (pack t e f Y)) (given U)) (front U (given U)) mirror := by
  have b : ¬ le (enlarge U (pack t e f Y)) U := fun h => n (h _ (.inr fun _ v => v))
  exact .left ⟨(same l).mpr (fun _ v => v),fun u => b ((same l).mp u)⟩ (asksAll _)
    (by rw [copiedAt];exact n) (.here ⟨.inr (fun _ v => v),n⟩)

theorem imitateStream (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) :
    let U := J (several m) t
    recorded m t e f simple 0 (given U) mirror id ∧
    spans (J m t) (atAddress m t e f simple 0 (given U) mirror [false]) id := by
  have k (Y) (p : allBad (J m t) Y) : ¬ (J (several m) t).holds (pack t e f Y) := by
    rw [disjunction a g]
    exact fun ⟨_,v⟩ => p _ v
  refine ⟨⟨(same _).mpr (fun _ v => v),fun Y p => ⟨Y,fun _ => rfl,?_⟩⟩,
    fun Y p => ⟨Y,fun _ => rfl,_,imitateChange (k Y p) _⟩⟩
  exact (guidedFacts (imitateChange (k Y p) (outer m t))).2.2.2

end F17.ProperArguments
