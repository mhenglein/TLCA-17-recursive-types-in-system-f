import FrontierResearch.ProperArguments.Locate

/-! Give each row its own independent child set. The policy
coding these alternatives does not consult the carrier. -/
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


abbrev Rows := Nat → SetD
noncomputable def key (i : Nat) (z : Node) : Node := (i,stamp z,0)
def room (i : Nat) : SetD := fun x => x.1 = i
def offers (X : Test) := ∃ i, X = below (room i)
def several (m : Policy) := menu m offers
noncomputable def matrix (Y : Rows) : Matrix := fun w z =>
  ∃ i, Y i z ∧ w = key i z
noncomputable def entries (t : Ty) (Y : Rows) := ChildChoices.input t (matrix Y)
noncomputable def pack (t e f Y) := thin e f (entries t Y)
noncomputable def traceAt (t : Ty) (f : Node → Node) (i z) := f (source t (key i z) z)

variable {Y : Rows} {i j : Nat} {w w' : Node}

theorem keyEq (h : key i w = key j w') : i = j ∧ w = w' :=
  ⟨congrArg Prod.fst h,inject (congrArg (fun x => x.2.1) h)⟩

theorem possibleRow (p : (J m t).holds (Y i)) :
    (J (several m) (T t)).holds (entries t Y) := by
  rw [layerJ]
  intro L X _ g h
  have j : (arr (below (room i)) (J (several m) t)).holds (ChildChoices.first t (matrix Y)) := by
    intro S r
    rw [ChildChoices.imageAt]
    apply (independent m offers t base _).mpr
    apply (J m t).smaller _ p
    rintro w ⟨u,v,k,b,rfl⟩
    have e : k = i := r _ v
    rwa [← e]
  have a : (several m).permits (markers every) (below (room i)) :=
    allowed ⟨i,rfl⟩ _
  apply X.smaller _ (h _ _ a _ j _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  obtain ⟨w,y,b,rfl,k⟩ := entry.mp u
  exact ⟨0,⟨0,⟨_,⟨single _,k,(fitsOne _ _).mpr (mark.mpr trivial)⟩,
    (fitsOne _ _).mpr ⟨w,y,b,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

theorem someKey (p : ∀ i, ¬ (J m t).holds (Y i)) (i) : ∃ w, Y i w := by
  apply Classical.byContradiction
  intro h
  exact p i ((J m t).smaller (fun w k => False.elim (h ⟨w,k⟩)) (J m t).empty)

def complete (Y : Rows) (S : SetD) := ∀ i z, Y i z → S (column (key i z))
noncomputable def partialAnswer (Y : Rows) (p : ∃ w, Y 0 w) : Test where
  holds S := ¬ complete Y S
  empty h := h 0 _ p.choose_spec
  smaller k h a := h (fun i w b => k _ (a i w b))

theorem failedRows (p : ∀ i, ¬ (J m t).holds (Y i)) :
    ¬ (J (several m) (T t)).holds (entries t Y) := by
  let B := partialAnswer Y (someKey p 0)
  have ok : (handler (several m) (J (several m) t) B).holds (gates t (matrix Y)) := by
    intro L X a j hj u _ h _ c
    obtain ⟨w,r⟩ := someKey p 0
    obtain ⟨i,rfl⟩ := (a.2 ⟨_,(gateOut.mp (c _ w r)).1⟩).2
    apply p i
    apply (independent m offers t base _).mp
    apply (J _ _).smaller _ (hj (room i) (fun _ k => k))
    rintro z ⟨x,k,rfl⟩
    obtain ⟨y,⟨l,_,e⟩,d⟩ := (gateOut.mp (c _ x k)).2
    obtain ⟨rfl,rfl⟩ := keyEq e
    exact ⟨_,d,(fitsOne _ _).mpr rfl⟩
  intro h
  rw [layerJ] at h
  apply h _ _ ((several m).all B) _ ok
  intro i z b
  exact entry.mpr ⟨_,z,⟨i,b,rfl⟩,rfl,_,z,⟨i,b,rfl⟩,rfl⟩

theorem disjunction (a : Embeds 0 (T t) t e d) (g : Select e d f) (m Y) :
    (J (several m) t).holds (pack t e f Y) ↔ ∃ i, (J m t).holds (Y i) := by
  rw [pack,TraceSubsets.preserved a g]
  constructor
  · intro h
    exact Classical.byContradiction fun p => failedRows (fun i w => p ⟨i,w⟩) h
  exact fun ⟨_,k⟩ => possibleRow k


noncomputable def row (t : Ty) (f : Node → Node) (W : SetD) : Rows :=
  fun i z => W (traceAt t f i z)

theorem projectRow (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : sub x (pack t e f Y)) (i) : sub (row t f x i) (Y i) := by
  intro z k
  rcases h _ k with c|⟨p,⟨u,v,⟨j,h',rfl⟩,rfl⟩,l⟩
  · exact False.elim (ExactResources.singleNe _ ((ExactResources.costOnly a (g _) 0).mp c).symm)
  obtain ⟨rfl,rfl⟩ := keyEq (ChildChoices.sourceEq (ExactResources.inject a g l)).1
  exact h'

theorem reassemble (h : sub x (pack t e f Y)) : sub x (pack t e f (row t f x)) := by
  intro z k
  rcases h _ k with c|⟨p,⟨u,v,⟨j,_,rfl⟩,rfl⟩,rfl⟩
  · exact .inl c
  exact .inr ⟨_,⟨_,v,⟨j,k,rfl⟩,rfl⟩,rfl⟩

theorem badProjection (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : sub x (pack t e f Y)) (u : ¬ (J (several m) t).holds x) (i) :
    sub (row t f x i) (Y i) ∧ ¬ (J m t).holds (row t f x i) :=
  ⟨projectRow a g h i,fun p =>
    u ((J _ _).smaller (reassemble h) ((disjunction a g m _).mpr ⟨i,p⟩))⟩

end F17.ProperArguments
