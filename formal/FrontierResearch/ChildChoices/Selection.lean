import FrontierResearch.ChildChoices.Matrix

/-! A failing family has a single choice of replies that carries
every offered counterexample to a counterexample. -/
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


def supports (U : Test) (K : Test → Prop) (r : Node → Node) :=
  ∃ X, K X ∧ ∀ S, X.holds S → U.holds (pushSet r S)

theorem refused (h : ¬ supports (J m t) K r) :
    (handler (menu m K) (J (menu m K) t) missing).holds (gates t (graph r)) := by
  intro L X a j hj u _ p _ b
  apply h
  refine ⟨X,a.2 (fun i => (gateOut.mp (b i)).1),fun S e => ?_⟩
  apply (independent m K t base _).mp
  apply (J _ _).smaller _ (hj _ e)
  rintro z ⟨w,⟨i,d,rfl⟩,rfl⟩
  obtain ⟨y,g,c⟩ := (gateOut.mp (b i)).2
  change y = r i at g
  subst y
  exact ⟨_,c,(fitsOne _ _).mpr d⟩

theorem necessary (h : (J (menu m K) (T t)).holds (input t B))
    (w : picks B r) : supports (J m t) K r := by
  apply Classical.byContradiction
  intro p
  rw [layerJ] at h
  apply h _ _ ((menu m K).all missing) _ (refused p)
  intro i
  exact entry.mpr ⟨i,r i,w i,rfl,i,r i,rfl,rfl⟩

def enabled (t : Ty) (B : Matrix) (g : SetD) : Matrix :=
  fun i y => B i y ∧ g (gate t i y)

theorem callAt {L g} {Y : Test}
    (w : (handler (menu m K) (J (menu m K) t) Y).holds g)
    (a : (menu m K).permits (markers (active (enabled t B g))) X)
    (u : ∀ S, X.holds S → (J m t).holds (targets C S))
    (v : ∀ i, active (enabled t B g) i → ∃ y, C i y ∧ g (gate t i y)) :
    Y.holds (call (atType (input t B) L) g) := by
  have j : (arr X (J (menu m K) t)).holds (first t C) := by
    intro S e
    rw [imageAt]
    exact (independent m K t base _).mpr (u _ e)
  apply Y.smaller _ (w _ _ a _ j _ (arr X Y).empty _ (payload _ X).empty)
  intro z h
  obtain ⟨i,y,p,rfl,d⟩ := entry.mp h
  have s : active (enabled t B g) i := ⟨y,p,d⟩
  obtain ⟨y',p',d'⟩ := v _ s
  exact ⟨0,⟨0,⟨_,⟨single _,d',(fitsOne _ _).mpr (mark.mpr s)⟩,
    (fitsOne _ _).mpr ⟨i,y',p',rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

theorem sufficient (h : ∀ r, picks B r → supports (J m t) K r) :
    (J (menu m K) (T t)).holds (input t B) := by
  rw [layerJ]
  intro L Y _ g w
  by_cases e : ∀ i, active (enabled t B g) i
  · have z : ∃ r, picks (enabled t B g) r := Classical.axiomOfChoice e
    obtain ⟨r,k⟩ := z
    obtain ⟨X,a,f⟩ := h r (fun i => (k i).1)
    refine callAt (C:=graph r) w (permits (X:=X) (fun _ => a) _) ?_
      (fun i _ => ⟨r i,rfl,(k i).2⟩)
    intro S b
    apply (J m t).smaller _ (f _ b)
    rintro y ⟨i,v,u⟩
    exact ⟨i,v,u⟩
  refine callAt (C:=enabled t B g) w (permits (X:=least) (fun p => False.elim (e p)) _) ?_ ?_
  · intro S b
    apply (J m t).smaller _ (J m t).empty
    rintro y ⟨i,v,_⟩;exact False.elim (b i v)
  rintro i ⟨y,v⟩
  exact ⟨y,v,v.2⟩

theorem iffPicks :
    (J (menu m K) (T t)).holds (input t B) ↔ ∀ r, picks B r → supports (J m t) K r :=
  ⟨fun h _ => necessary h,sufficient⟩

end F17.ChildChoices
