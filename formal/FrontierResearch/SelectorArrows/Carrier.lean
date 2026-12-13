import FrontierResearch.SelectorArrows.Law
import FrontierResearch.FiniteSelectors.Carrier

/-! A separate pair of occurrences of C at opposite signs under A,B.
Every nested component consequently occurs at both signs as well. -/
namespace F17.SelectorArrows.Carrier
open Diagonal ProperSubtree
open F17.Stream (liftClosed)
open FiniteSelectors.Carrier (body handler payload coversBare)

def arg (i) := Ty.arr (ty i) (.var 0)
def M (i) := Ty.all (body (arg i))

theorem okArg (i) : (arg i).ok 1 := ⟨Stream.larger (shape i).1,Nat.zero_lt_succ _⟩

theorem valid (i) : (M i).ok 0 :=
  ⟨⟨Pok (show Ty.ok 1 (.arr (arg i) (arg i)) from ⟨okArg i,okArg i⟩),
    Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem safeM (i) : check true (M i) := by
  simp [M,body,handler,payload,P,arg,Ty.liftAt,liftClosed (shape i).1,check,(shape i).2]

theorem distinct (i j) : M i ≠ ty j := by
  cases j with
  | atom s => cases s <;> simp [M,body,handler,ty,FiniteSelectors.sel,FiniteSelectors.spine]
  | arr => intro e; cases e

theorem descendants (i p) : covers members p (ty i) := by
  induction i generalizing p with
  | atom s => exact coversBare _ _ (FiniteSelectors.shape s).2.1
  | arr a b l r => exact ⟨⟨fun _ => ⟨a,rfl⟩,l _⟩,⟨fun _ => ⟨b,rfl⟩,r _⟩⟩

theorem signs (i) (s : Scope) : covers s true (M i) ↔
    (s true (ty i) ∧ covers s true (ty i)) ∧ (s false (ty i) ∧ covers s false (ty i)) := by
  simp [M,body,handler,payload,P,arg,Ty.liftAt,liftClosed (shape i).1,covers,Ty.ok,(shape i).1,
    and_comm,and_left_comm,and_assoc]

theorem covered (i) : covers members true (M i) :=
  (signs i _).mpr ⟨⟨⟨i,rfl⟩,descendants _ _⟩,⟨⟨i,rfl⟩,descendants _ _⟩⟩

theorem active (i) : i ∈ tags (M i) := by
  obtain ⟨j,m,e⟩ := ((signs i _).mp (listed (covered i)).1).1.1
  exact (injective e).symm ▸ m

theorem outside (a b) :
    (∀ l, ¬ covers (upward l) true (M (.arr a b))) ∧
    (∀ t, ¬ covers (Exact.scope t) true (M (.arr a b))) ∧
    ¬ covers FiniteSelectors.selectors true (M (.arr a b)) ∧ ¬ bare (M (.arr a b)) := by
  have k : ¬ covers FiniteSelectors.selectors true (M (.arr a b)) := by
    intro u
    obtain ⟨_,e⟩ := ((signs _ _).mp u).1.1
    cases e
  refine ⟨fun _ p => (by decide : false ≠ true) (((signs _ _).mp p).2.1).1,
    ?_,k,fun h => k (coversBare _ _ h)⟩
  intro t p
  have z := ((signs _ _).mp p).1
  have y : ty (.arr a b) = t := z.1
  have w : ty a = t := z.2.1.1 (shape a).1
  have h := (strict (t := ty a) (n := ty (.arr a b)) (by simp [ty,below])).1
  rw [y,w] at h
  exact Nat.lt_irrefl _ h

theorem exclusion (i) {c r a f} (p : Has 0 [] c (.arr a (M i)))
    (v : Has 0 [] r (Interaction.recursion (M i) f)) : ¬ Algebra.Law (M i) c r :=
  noRule (valid i) (safeM i) (covered i) p v

end F17.SelectorArrows.Carrier
