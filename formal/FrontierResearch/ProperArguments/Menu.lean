import FrontierResearch.ChildChoices.Results

/-! When any markers are present suppress simultaneous
even labels. This retains every option at the marker site. -/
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
open ChildChoices (copy pushSet rename up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}

def hit (A : SetL) := ∃ x, A (ChildChoices.markAt x)

def menu (m : Policy) (K : Test → Prop) : Policy where
  permits A X := m.permits (low A) X ∧ (hit A → low A = nothing _ ∧ K X)
  all X := ⟨m.all X,fun ⟨_,h⟩ => False.elim h⟩

theorem allowed {S} (h : K X) (m) :
    (menu m K).permits (markers S) X :=
  ⟨by rw [lower];exact m.all _,fun _ => ⟨lower _,h⟩⟩

-- Same lifting argument as C130. The new clause is used only
-- outside the copy, when a marker is tested.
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
        ⟨by rwa [plainLow],fun ⟨i,p⟩ => False.elim (noMark L i p)⟩
      have w := h _ _ a
      rw [typeCopy,plainLow] at w
      exact (i _ _).mp w
    intro h L X g
    rw [typeCopy,i]
    exact h _ _ g.1

def le (U V : Test) := ∀ S, U.holds S → V.holds S

theorem outsideIff : outside U X ↔ ¬ le X U := by
  constructor
  · rintro ⟨S,a,b⟩ e
    exact a (e _ b)
  intro g
  obtain ⟨S,h⟩ := Classical.not_forall.mp g
  obtain ⟨v,w⟩ := Classical.not_imp.mp h
  exact ⟨S,w,v⟩

theorem diagonal (m K t) :
    (J (menu m K) (T t)).holds (ChildChoices.input t diag) ↔ ∃ X, K X ∧ le X (J m t) := by
  rw [layerJ]
  constructor
  · intro h
    apply Classical.byContradiction;intro g
    have c : (handler (menu m K) (J (menu m K) t) missing).holds (gates t diag) := by
      intro A X a j hj u _ p _ b
      apply g
      refine ⟨X,(a.2 ⟨leaf 0,(gateOut.mp (b _)).1⟩).2,fun S k => ?_⟩
      apply (independent m K t base _).mp
      apply (J _ _).smaller _ (hj _ k)
      rintro z ⟨i,w,rfl⟩
      obtain ⟨y,e,r⟩ := (gateOut.mp (b i)).2
      change y = i at e;subst y
      exact ⟨_,r,(fitsOne _ _).mpr w⟩
    apply h _ _ ((menu m K).all missing) _ c
    exact fun i => entry.mpr ⟨i,i,rfl,rfl,i,i,rfl,rfl⟩
  rintro ⟨X,k,l⟩ A Y _ g h
  have j : (arr X (J (menu m K) t)).holds (ChildChoices.first t diag) := by
    intro S r
    rw [ChildChoices.imageAt]
    apply (independent m K t base _).mpr
    apply (J m t).smaller _ (l _ r)
    rintro _ ⟨i,d,e⟩
    cases e;exact d
  apply Y.smaller _ (h _ _ (allowed (S:=every) k _) _ j _ (arr X Y).empty _ (payload _ X).empty)
  intro z h
  obtain ⟨i,y,r,rfl,p⟩ := entry.mp h
  exact ⟨0,⟨0,⟨_,⟨single _,p,(fitsOne _ _).mpr (mark.mpr trivial)⟩,
    (fitsOne _ _).mpr ⟨i,y,r,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

end F17.ProperArguments
