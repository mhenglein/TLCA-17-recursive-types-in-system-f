import FrontierResearch.PackageDepth.Initial

/-! At a star, looking only at that component suffices. At the new root recover the extended initial interpretation exactly. -/
namespace F17.PackageDepth
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (label y d need use omitArg atLabel)
open EarlierChoice (box)
open NestedChoices (F)
open ChargedTests (rigid)
namespace Bottom
open ChoiceUnions (World Pair reaches here below chain key keyOK)
open BranchOffers (star View Live constant)
variable {m n : Nat} {L : Labels} {V : Table Space} {i j k : Space}

def expr (m : Nat) : Ty → (Nat → View) → View
  | .var i, σ => σ i
  | .arr t u, σ => BranchOffers.implies (expr m t σ) (expr m u σ)
  | .all t, σ => Floor.allE m (fun X => expr m t (front X σ))
def env (σ : Ctx floor) := fun j => read (σ j)

theorem high (m t σ p) : (expr m t σ).high p =
    ChoiceUnions.interp (star p) t (BranchOffers.high p σ) := by
  induction t generalizing σ with
  | var _ => rfl
  | arr _ _ f g =>
    simp only [expr,BranchOffers.implies,f,g,ChoiceUnions.interp]
    rfl
  | all _ f =>
    simp only [expr,Floor.allE,front,BranchOffers.highAdd,f,ChoiceUnions.interp]
    rfl

theorem equal {X Y : View} (e : X.now = Y.now) (h : X.high = Y.high) : X = Y := by
  cases X;cases Y;cases e;cases h;rfl

theorem readArr (U Y) :
    read (arr floor U Y) = BranchOffers.implies (read U) (read Y) := by
  have e : arr floor U Y none = (BranchOffers.implies (read U) (read Y)).now := by
    funext z
    apply propext
    constructor
    · exact fun h => ⟨fun p i _ => h (some (p,i)) trivial,h none trivial⟩
    rintro h (_|⟨p,i⟩) _
    · exact h.2
    exact h.1 p i (ChoiceUnions.below _)
  have g : (read (arr floor U Y)).high = (BranchOffers.implies (read U) (read Y)).high := by
    funext p i z
    apply propext
    constructor
    · exact fun h j k => h (some (p,j)) ⟨rfl,k⟩
    rintro h (_|⟨q,j⟩) a
    · cases a
    obtain ⟨rfl,b⟩ := a
    exact h j b
  exact equal e g

theorem envFront (σ : Ctx floor) X :
    env (front X σ) = front (read X) (env σ) := by
  funext i
  cases i <;> rfl

theorem highAt (m t σ p X) :
    (expr m t (front (read X) σ)).high p =
      (expr m t (front (BranchOffers.start ((read X).high p)) σ)).high p := by
  simp only [high,front,BranchOffers.highAdd]
  rfl

theorem bridge (m t) (σ : Ctx floor) (hσ : ∀ i, live order (σ i)) :
    read (interp floor m t σ) = expr m t (env σ) := by
  induction t generalizing σ with
  | var _ => rfl
  | arr _ _ l r => rw [interp,expr,readArr,l _ hσ,r _ hσ]
  | all t h =>
    let f := fun X => expr m t (front X (env σ))
    let g := interp floor m (.all t) σ
    have e (X) (v : Live (read X)) : read (interp floor m t (front X σ)) = f (read X) := by
      rw [h,envFront]
      rintro (_|n)
      · exact liveAt.mpr v
      exact hσ n
    have r : (read g).high = (Floor.allE m f).high := by
      funext p i z
      apply propext
      constructor
      · intro w L X v k
        have a := w (some (p,i)) ⟨rfl,here i⟩ L (write (BranchOffers.start X))
          ⟨⟨fun _ => (star p).legal v,fun _ _ h => False.elim h⟩,v⟩ k
        change (read (interp floor m t (front (write (BranchOffers.start X)) σ))).high p i _ at a
        rw [e (write (BranchOffers.start X)) ⟨fun _ => (star p).legal v,fun _ _ h => False.elim h⟩,readWrite] at a
        exact a
      rintro w (_|⟨q,j⟩) u L X v k
      · cases u
      obtain ⟨rfl,b⟩ := u
      have vx : ∀ n, live order (front X σ n) := by
        rintro (_|n)
        · exact liveAt.mpr v.1
        exact hσ n
      apply valid (A := floor) (σ := front X σ) vx m t (i := some (p,i)) (j := some (p,j)) ⟨rfl,b⟩
      · change (read (interp floor m t (front X σ))).high p i _
        rw [e _ v.1]
        unfold f
        rw [highAt]
        exact w _ _ v.2 k
    have n : (read g).now = (Floor.allE m f).now := by
      funext z
      apply propext
      constructor
      · intro w
        refine ⟨fun p => ?_,fun L X v k => ?_⟩
        · change (Floor.allE m f).high p none z
          rw [← r]
          exact valid (A := floor) (σ := σ) hσ m (.all t) (i := none) (j := some (p,none)) trivial _ w
        have a := w none trivial L (write X) v k
        change (read (interp floor m t (front (write X) σ))).now _ at a
        rw [e (write X) (Floor.liveE v),readWrite] at a
        exact a
      rintro w (_|⟨p,i⟩) u L X v k
      · change (read (interp floor m t (front X σ))).now _
        rw [e _ (Floor.liveE v)]
        exact w.2 _ _ v k
      have a : (read g).high p none z := by rw [r];exact w.1 p
      exact a (some (p,i)) ⟨rfl,ChoiceUnions.below i⟩ L X v k
    exact equal n r

end Bottom

end F17.PackageDepth
