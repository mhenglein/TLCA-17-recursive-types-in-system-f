import FrontierResearch.ChildChoices.Square

/-! Trim the arguments to the demands of all selected diagonal
tokens, omitting even the demands of constants. The resulting
observation does not mention a policy or a carrier judgment. -/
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

open TraceSubsets (after)
open EmptyPath (absent emptySlot)

abbrev Family := Node → Node
def demand (d : Family) : SetD := fun y => ∃ i, member y (forest.tm.arg (d i))

noncomputable def mask : Ty → Family → SetD
  | .var _, _ => fun _ => True
  | .arr _ t, d => after forest.tm (demand d) (mask t (forest.tm.result ∘ d))
  | .all t, d => after forest.ty (nothing _) (mask t (forest.ty.result ∘ d))

noncomputable def result : Ty → Node → Node
  | .var _ => id
  | .arr _ t => result t ∘ forest.tm.result
  | .all t => result t ∘ forest.ty.result

noncomputable def fixed (t : Ty) (f : Family) := mask t (fun i => q t f i i)
noncomputable def readBack (t : Ty) (e : Tm) (f : Family) (Y : SetD) :=
  expand t e f (fixed t f) (result t) Y

theorem terminalMap (h : Drive l t σ v b R) : b = result t := by
  induction h with
  | var => rfl
  | arrow _ _ ih => rw [result,ih]
  | poly _ _ ih => rw [result,ih]

theorem enables {d : Family} (c : ∀ i, absent (d i)) (t i) : mask t d (d i) := by
  induction t generalizing d with
  | var => trivial
  | arr _ t _ ih =>
    exact ⟨(fitsMembers _ _).mpr (fun _ h => ⟨i,h⟩),
      ih (d:=forest.tm.result ∘ d) (fun _ => EmptyPath.step (c _))⟩
  | all t ih =>
    refine ⟨?_,ih (d:=forest.ty.result ∘ d) (fun _ => (emptySlot (c _)).2)⟩
    rw [(emptySlot (c i)).1];exact fitsEmpty _

theorem minimum {d : Family} (h : Drive l t σ v b R) (c : ∀ i, v (d i)) :
    Drive l t σ (mask t d) (result t) R ∧ sub (mask t d) v := by
  induction h generalizing d with
  | var => exact ⟨.var _ _,fun _ p => p⟩
  | @arrow s t σ x v b R a h ih =>
    have w : sub (demand d) x := by
      rintro z ⟨i,k⟩
      exact (fitsMembers _ _).mp (c i).1 _ k
    obtain ⟨g,r⟩ := ih (d:=forest.tm.result ∘ d) (fun i => (c i).2)
    refine ⟨.arrow ((interp _ _ _).smaller w a) g, fun z k => ⟨?_,r _ k.2⟩⟩
    exact (fitsMembers _ _).mpr (fun _ p => w _ ((fitsMembers _ _).mp k.1 _ p))
  | @poly t σ L X v b R a h ih =>
    obtain ⟨g,r⟩ := ih (d:=forest.ty.result ∘ d) (fun i => (c i).2)
    refine ⟨.poly (l.all X) g,fun z k => ⟨?_,r _ k.2⟩⟩
    exact (fitsMembers _ _).mpr (fun _ p => False.elim ((fitsMembers _ _).mp k.1 _ p))

theorem trim {d : Tm} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow m t) t base v b R) (u : ¬ R.holds (project v b (test t e f))) :
    Drive (narrow m t) t base (fixed t f) (result t) R ∧ sub (fixed t f) v :=
  minimum h (fun i => (live a g h u i).1)


theorem smallerMask {x} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow m t) t base v b R) (u : ¬ R.holds (project v b (test t e f)))
    (k : responds t e f (fixed t f) (result t) B x) : responds t e f v b B x := by
  rw [terminalMap h]
  obtain ⟨y,p,r,s⟩ := k
  exact ⟨y,p,(trim a g h u).2 y r,s⟩

theorem everyCover (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (k : ∀ x, responds t e f (fixed t f) (result t) B x) (m : Policy) :
    ∃ r, picks B r ∧ reflects (J m t) r := by
  obtain ⟨v,b,R,h,u⟩ := failing a g m
  exact cover a g h u (fun x => smallerMask a g h u (k x))

theorem included (g : Select e d f) (t Y) : sub Y (readBack t e f Y) :=
  fun x p => selected g (B:=rows Y) p (enables (d:=fun i => q t f i i)
    (fun _ => erased g _ _ _) _ x) rfl

theorem universal (a : Embeds 0 (T t) t e d) (g : Select e d f) (m Y) :
    (J m t).holds (readBack t e f Y) ↔ (J m t).holds Y := by
  obtain ⟨v,b,R,h,u⟩ := failing a g m
  exact ⟨(J _ _).smaller (included g _ _),fun p =>
    (J _ _).smaller (fun _ c => smallerMask a g h u c) ((preserve a g h u Y).mpr p)⟩

theorem partialIdentity (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Select e d f)
    {D : Nat → SetD} (k : ∀ n, sparse.holds (D n)) (i z) :
    readBack t e f (lines t D) (line t i z) ↔ D i z := by
  obtain ⟨v,b,R,h,u⟩ := failing a g signals
  exact ⟨fun p => (identity o a g h u k i z).mp (smallerMask a g h u p),
    fun p => included g _ _ _ ⟨_,_,p,rfl⟩⟩


theorem silent (a : Embeds 0 (T t) t e d) (g : Select e d f) (x) :
    ¬ readBack t e f (nothing _) x := by
  obtain ⟨v,b,R,h,u⟩ := failing a g signals
  exact fun p => (live a g h u x).2.2
    (more (B:=rows (nothing _)) (C:=except x) (fun _ _ w => False.elim w) x
      (smallerMask a g h u p))

end F17.ChildChoices
