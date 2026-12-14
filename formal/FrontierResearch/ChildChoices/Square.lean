import FrontierResearch.ChildChoices.Balance

/-! Distinct guarded entries cannot be handled by additive
row and column demands in every proper spine domain. -/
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

variable {v : SetD} {b : Node → Node} {R : Test} {S Y : SetD}
open TraceSubsets (passed sameName inside monotone)
open scoped ChargedTests
open ChargedTests (guarded rigid fixed basic market freeRates forces price Prices bill amount Plan standard)
open ExactResources (weight weightZero weightOne weightSum singleNe)
open EmptyPath (emptyPath)

open EmptyPath (absent step emptySlot)
variable {a₀ a₁ a₂ a₃ : Node} {l : Policy} {σ : Assign}


theorem erased (g : Select e d f) (t x y) : absent (q t f x y) :=
  fun h => (coded _ _ _ (fun _ _ => False)).mp
    ((PairedTraces.compare EmptyPath.never (g _) (g _)).mpr h)

theorem failing (a : Embeds 0 (T t) t e d) (g : Select e d f) (m) :
    ∃ v b R, Drive (narrow m t) t base v b R ∧ ¬ R.holds (project v b (test t e f)) :=
  TraceSubsets.failing (σ:=base) (t:=t) (l:=narrow m t) (x:=test t e f)
    (fun p => no m t ((TraceSubsets.preserved a g _ _).mp p))

theorem distinct {i j : Nat} (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (e : line t i x = line t j y) : i = j ∧ x = y := by
  obtain ⟨v,b,R,h,u⟩ := failing a g signals
  have k := (live a g h u (line t i x)).1
  exact diagonal o a g h u i j x y (by rwa [← e]) (by rw [← e])

theorem notSquare (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (i j x y) (l : ¬ (i = j ∧ x = y)) :
    let p := line t i x
    let r := line t j y
    ¬ square t (q t f p p) (q t f p r) (q t f r p) (q t f r r) := by
  intro p r s
  obtain ⟨v,b,R,h,u⟩ := failing a g signals
  have c : (q t f p p).1 ≠ (q t f r p).1 := by
    rw [qHead g,qHead g]
    exact fun k => l (distinct o a g (inject k))
  have k := terminal o h s (erased g _ _ _) (erased g _ _ _) (erased g _ _ _) (erased g _ _ _)
    (rigidLine o a g p i x) (rigidLine o a g p j y)
    (rigidLine o a g r i x) (rigidLine o a g r j y) c
  have z := activeAcross h s (erased g _ _ _) (live a g h u p).1 (live a g h u r).1
  exact l (diagonal o a g h u i j x y z k)

end F17.ChildChoices
