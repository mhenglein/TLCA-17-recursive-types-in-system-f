import FrontierResearch.LimitedOffers.Handler

/-! The package retains its fixed closed component under both binders. No free assignment is used for that component. -/
namespace F17.LimitedOffers
open SwappedModels (front)
open ExactResources (Bag bag single Pred nothing fits fitsOne fitsEmpty trace)
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M)
open ChoiceUnions (Tree World Tip Mark persistent Policy label key keyOK base y d markedOK
  reaches here below last chain later variance fromHere same included arr allT layer handler
  payload test interp need use omitArg useAt atLabel)
open EarlierChoice (box)
variable {s : Ty} {i : Nat}

open ChoiceUnions (Assignment init initOK unfoldT)
open FiniteSpecialisation.Relative (b)
open EarlierChoice (block)

def field (m : Policy forest) (U A : Mark) :=
  allT m (fun X => arr forest (arr forest X U) (arr forest (layer m X) A))
def pack (m : Policy forest) (U : Mark) := allT m (fun Y => arr forest (field m U Y) Y)

theorem frozen (m : Policy forest) (o : s.ok 0) (σ) : interp m s σ = test m s := by
  suffices ∀ k t, Ty.ok k t → ∀ σ τ : Assignment forest, (∀ i, i < k → σ i = τ i) →
      interp m t σ = interp m t τ from this _ s o σ (init forest) (by simp)
  intro k t h
  induction t generalizing k with
  | var i => intro σ τ e; exact e i h
  | arr _ _ f g =>
    intro σ τ e
    rw [interp,interp,f _ h.1 _ _ e,g _ h.2 _ _ e]
  | all b f =>
    intro σ τ e
    change allT m (fun X => interp m b (front X σ)) =
      allT m (fun X => interp m b (front X τ))
    congr 1
    funext X
    apply f _ h
    rintro (_|j) z
    · rfl
    exact e j (by omega)

theorem shape (m) (o : s.ok 0) : test m (box s) = pack m (test m s) := by
  unfold test box block b
  simp only [interp,unfoldT,a,front,frozen m o]
  rfl

theorem foldShape (m) :
    test m M = allT m (fun Y => arr forest (field m Y Y) Y) := by
  change test m (.all (.arr (.all (.arr (.arr a (.var 1)) (.arr (T a) (.var 1)))) a)) = _
  simp only [test,interp,unfoldT,a,front]
  rfl

def Stable (s : Ty) := ∀ i, fromHere none (test (menu i) s) (test (menu 0) s)

theorem noNew (h : Stable s) (i w) :
    fromHere w (test (menu i) s) (test (menu 0) s) := fun j _ => h i j (below _)

end F17.LimitedOffers
