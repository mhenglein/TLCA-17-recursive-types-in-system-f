import FrontierResearch.ProperArguments.Greatest

/-! Adding precisely the recovered candidate must change a
proper argument and then one universal inside that argument. -/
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


noncomputable def breaks (m : Policy) (K : Test → Prop) (s : Ty) (y : SetD) (X : Test) :=
  ∃ τ, loses (interp (menu m K) s τ) (interp (menu m (plus K X)) s τ) y

theorem oneArgument (h : greatest (possible m r x) (outside U)) :
    ∃ s y, Uses r s y ∧ maximum (breaks m (outside U) s y) U := by
  obtain ⟨s,y,τ,k,u⟩ := useOption h
  refine ⟨s,y,k,⟨τ,u⟩,?_⟩
  rintro X ⟨σ,p,q⟩
  apply Classical.byContradiction
  intro e
  have l : plus (outside U) X = outside U := by
    funext V;apply propext
    exact ⟨fun h => h.elim id (fun v => v.symm ▸ outsideIff.mpr e),Or.inl⟩
  rw [l] at q
  exact q p

noncomputable def clause (m : Policy) (K : Test → Prop) (t : Ty)
    (x : SetD) (τ : Assign) (X : Test) :=
  (interp (menu m K) t (front X τ)).holds x

def admitsAll (K P : Test → Prop) := ∀ X, K X → P X

structure Site (m : Policy) (U : Test) (t : Ty) (x : SetD) (σ : Assign) : Prop where
  admits : admitsAll (outside U) (clause m (outside U) t x σ)
  refuses : ¬ clause m (outside U) t x σ U

theorem Site.greatest (h : Site m U t x σ) :
    maximum (fun X => ¬ clause m (outside U) t x σ X) U :=
  ⟨h.refuses,fun _ p => Classical.byContradiction fun e => p (h.admits _ (outsideIff.mpr e))⟩

inductive Reach (m : Policy) (U : Test) : Bool → Ty → SetD → Prop where
  | stop {t x σ A : _} : hit A → low A = nothing _ → Site m U t (atType x A) σ →
      Reach m U false (.all t) x
  | left {p s t x y : _} : sub y (needs x) → Reach m U (!p) s y → Reach m U p (.arr s t) x
  | right {p s t x y : _} : sub y (needs x) → Reach m U p t (call x y) → Reach m U p (.arr s t) x
  | poly {p t x A : _} : Reach m U p t (atType x A) → Reach m U p (.all t) x

theorem locate (h : diff p (interp (menu m (plus (outside U) U)) t σ)
    (interp (menu m (outside U)) t σ) x) : Reach m U p t x := by
  induction t generalizing p σ x with
  | var i =>
    rw [interp,interp] at h
    cases p <;> exact False.elim (h.2 h.1)
  | arr s b i j =>
    rw [interp,interp] at h
    obtain ⟨y,r,q|q⟩ := arrowDiff h
    · exact .left r (i q)
    exact .right r (j q)
  | all t i =>
    rw [interp,interp] at h
    cases p
    · change loses _ _ _ at h
      obtain ⟨A,X,k,b⟩ := atAll h
      by_cases a : (interp (menu m (outside U)) t (front X σ)).holds (atType x A)
      · exact .poly (i (σ:=front X σ) ⟨a,b⟩)
      have l : hit A := Classical.byContradiction fun n =>
        a (h.1 _ _ ⟨k.1,fun d => False.elim (n d)⟩)
      obtain ⟨e,q|rfl⟩ := k.2 l
      · exact False.elim (a (h.1 _ _ ⟨k.1,fun _ => ⟨e,q⟩⟩))
      refine .stop l e (σ:=σ) ⟨?_,a⟩
      intro Z g
      exact h.1 A Z ⟨by rw [e];exact m.all _,fun _ => ⟨e,g⟩⟩
    change loses _ _ _ at h
    obtain ⟨A,X,k,b⟩ := atAll h
    exact .poly (i (σ:=front X σ) ⟨h.1 _ _ (extendLabel (fun _ => Or.inl) k),b⟩)

theorem oneSite (h : greatest (possible m r x) (outside U)) :
    ∃ s y, Uses r s y ∧ maximum (breaks m (outside U) s y) U ∧ Reach m U false s y := by
  obtain ⟨s,y,k,p⟩ := oneArgument h
  obtain ⟨σ,e⟩ := p.1
  exact ⟨s,y,k,p,locate (p:=false) e⟩


theorem fixedSite (h : greatest (possible m r x) (outside U)) :
    ∃ s y τ, Uses r s y ∧
      maximum (fun X => loses (interp (menu m (outside U)) s τ)
        (interp (menu m (plus (outside U) X)) s τ) y) U ∧ Reach m U false s y := by
  obtain ⟨s,y,k,b⟩ := oneArgument h
  obtain ⟨τ,e⟩ := b.1
  exact ⟨s,y,τ,k,⟨e,fun _ v => b.2 _ ⟨τ,v⟩⟩,locate (p:=false) e⟩

end F17.ProperArguments
