import FrontierResearch.ChildChoices.Signals

/-! One drive on the whole type acts as identity on every
partial function, with both missing and conflicting entries. -/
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

variable {i j : Nat} {D : Nat → SetD}

theorem apart (a : sparse.holds Y) (w : ¬ Y z) :
    ∃ y, y ≠ z ∧ sub Y (one y) := by
  by_cases k : ∃ x, Y x
  · obtain ⟨x,p⟩ := k
    exact ⟨x,fun e => w (e ▸ p),fun y q => a y x q p⟩
  refine ⟨leaf (z.1+1),fun e => ?_,fun y h => False.elim (k ⟨y,h⟩)⟩
  have r : z.1+1 = z.1 := congrArg Prod.fst e
  omega

theorem conflict (o : t.ok 0) (k : (J signals t).holds Y)
    (p : Y (line t i x)) (r : Y (line t i y)) : x = y := by
  let D (n : Nat) (z : Node) := n = i ∧ (z = x ∨ z = y)
  have c : sub (lines t D) Y := by
    rintro _ ⟨_,_,⟨rfl,rfl|rfl⟩,rfl⟩
    · exact p
    exact r
  exact (independentBits o D).mp ((J signals t).smaller c k) i x y
    ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩

variable (o : t.ok 0) (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow signals t) t base v b R) (u : ¬ R.holds (project v b (test t e f)))
include o a g h u

theorem identity (k : ∀ n, sparse.holds (D n)) (i z) :
    expand t e f v b (lines t D) (line t i z) ↔ D i z := by
  constructor
  · intro p
    apply Classical.byContradiction
    intro w
    obtain ⟨y,l,r⟩ := apart (k i) w
    let C (n : Nat) : SetD := if n = i then one y else D n
    have c : ∀ n, sparse.holds (C n) := by
      intro n;unfold C;split
      · rintro _ _ rfl rfl;rfl
      exact k n
    have m : sub (lines t D) (lines t C) := by
      rintro _ ⟨j,x,e,rfl⟩
      refine ⟨j,x,?_,rfl⟩
      unfold C;split
      · subst j;exact r x e
      exact e
    have g' := (preserve a g h u _).mpr ((independentBits o C).mpr c)
    have y' : lines t C (line t i y) := ⟨_,_,by simp [C,one],rfl⟩
    exact l (conflict o g' (expanded a g h u _ _ y')
      (more (B:=rows (lines t D)) (fun _ => m) _ p))
  exact fun p => expanded a g h u _ _ ⟨_,_,p,rfl⟩

theorem diagonal (i j x y) (p : v (q t f (line t i x) (line t j y)))
    (c : b (q t f (line t i x) (line t j y)) = b (q t f (line t i x) (line t i x))) :
    i = j ∧ x = y := by
  let D (n : Nat) (z : Node) := n = j ∧ z = y
  have k : ∀ n, sparse.holds (D n) := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl
  apply (identity o a g h u k i x).mp
  exact selected g (B:=rows (lines t D)) ⟨j,y,⟨rfl,rfl⟩,rfl⟩ p c

end F17.ChildChoices
