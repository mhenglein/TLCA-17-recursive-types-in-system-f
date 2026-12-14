import FrontierResearch.ChildChoices.Drive

/-! Probe the actual encoder on every possible replacement, using
only the same fixed observation of its output. -/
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


noncomputable def responds (t : Ty) (e : Tm) (f : Node → Node) (v : SetD) (b : Node → Node) (B : Matrix) : SetD := fun x =>
  project v b (call (closed e) (input t B)) (b (q t f x x))

theorem more (h : part B C) : sub (responds t e f v b B) (responds t e f v b C) := by
  rintro x ⟨u,k,l,rfl'⟩
  refine ⟨_,monotone ?_ _ _ k,l,rfl'⟩
  rintro _ ⟨i,y,w,rfl⟩
  exact ⟨i,y,h i y w,rfl⟩

theorem selected (g : Select e d f) (h : B x y)
    (w : v (q t f x y)) (k : b (q t f x y) = b (q t f x x)) :
    responds t e f v b B x :=
  ⟨_,inside g _ _ (.inr ⟨_,⟨x,y,h,rfl⟩,rfl⟩),w,k⟩

variable (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow m t) t base v b R) (u : ¬ R.holds (project v b (test t e f)))
include a g h u

theorem cover (k : ∀ x, responds t e f v b B x) :
    ∃ r, picks B r ∧ reflects (J m t) r := by
  apply (actualAt a m B).mp
  intro p
  apply u
  apply R.smaller _ (passed h p)
  rintro _ ⟨w,j,o,rfl⟩
  rcases j with j|⟨_,⟨i,y,j,rfl⟩,rfl⟩
  · exact ⟨w,inside g _ w (.inl j),o,rfl⟩
  change y = i at j;subst y
  exact k i

omit a g h u in
def mix (S Y : SetD) : Matrix := fun i j => Y j ∨ ¬ S i ∧ j = i

theorem extend (k : B x x) : responds t e f v b B x :=
  selected g k (live a g h u x).1 rfl

theorem exclude (d : ¬ (J m t).holds S) (p : (J m t).holds Y) :
    ∃ x, S x ∧ ¬ responds t e f v b (mix S Y) x := by
  apply Classical.byContradiction
  intro no
  have k : ∀ x, responds t e f v b (mix S Y) x := by
    intro x
    by_cases z : S x
    · exact Classical.byContradiction fun l => no ⟨x,z,l⟩
    exact extend a g h u (.inr ⟨z,rfl⟩)
  obtain ⟨r,w,q⟩ := cover a g h u k
  apply d
  apply q
  apply (J m t).smaller _ p
  rintro _ ⟨i,l,rfl⟩
  exact (w i).elim id (fun b => False.elim (b.1 l))

omit a g h u in
noncomputable def expand (t e f v b Y) := responds t e f v b (rows Y)

theorem expanded (Y) : sub Y (expand t e f v b Y) :=
  fun _ p => extend a g h u p

theorem preserve (Y) : (J m t).holds (expand t e f v b Y) ↔ (J m t).holds Y := by
  constructor
  · exact (J m t).smaller (expanded a g h u Y)
  intro p
  apply Classical.byContradiction
  intro z
  obtain ⟨x,k,r⟩ := exclude a g h u z p
  exact r (more (B:=rows Y) (fun _ _ w => .inl w) _ k)

end F17.ChildChoices
