import FrontierResearch.SelectorReader.Law
import FrontierResearch.FiniteSelectors.Carrier

/-! Instantiate the carrier family of #59 with a component outside its grammar. -/
namespace F17.SelectorReader.Carrier
open Diagonal (check safe bare)
open ProperSubtree
open FiniteSelectors.Carrier (body handler payload coversBare)

def arg := Ty.arr B (.var 0)
def M := Ty.all (body arg)

theorem okArg : arg.ok 1 := ⟨Stream.larger (shape .read).1,Nat.zero_lt_succ _⟩

theorem okM : M.ok 0 :=
  ⟨⟨Pok (show Ty.ok 1 (.arr arg arg) from ⟨okArg,okArg⟩),
    Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem safeM : check true M := by
  simp [M,body,handler,payload,P,arg,B,I,Ty.liftAt,check,safe,Instances.sign]

theorem freeM : Free M := by unfold Free; decide

theorem signs (s : Scope) : covers s true M ↔
    (s true B ∧ s true I) ∧ (s false B ∧ s false I) := by
  simp [M,body,handler,payload,P,arg,B,I,Ty.liftAt,covers,Ty.ok,and_comm,and_left_comm]

theorem covered : covers scope true M :=
  (signs _).mpr ⟨⟨⟨.read,rfl⟩,⟨.one,rfl⟩⟩,⟨⟨.read,rfl⟩,⟨.one,rfl⟩⟩⟩

theorem outside :
    (∀ l, ¬ covers (upward l) true M) ∧
    (∀ t, ¬ covers (Exact.scope t) true M) ∧
    ¬ covers SelectorArrows.members true M ∧ ¬ bare M ∧
    ¬ Returning.eligible M ∧ ¬ MIterator.Shape true (body arg) ∧
    ¬ Fibre.Body (body arg) := by
  have e : ¬ covers SelectorArrows.members true M := by
    intro u
    obtain ⟨i,p⟩ := ((signs _).mp u).1.1
    have v := (SelectorArrows.parse_eq _ _).mpr p
    rw [show SelectorArrows.parse B = none by rfl] at v
    cases v
  have h : ¬ MIterator.Shape true (body arg) := by
    intro u
    have k := Example.required u
    simp [body,handler,payload,P,Ty.liftAt,arg,B,I,Example.nonreturn,Returning.endsAt] at k
  refine ⟨fun _ p => (by decide : false ≠ true) (((signs _).mp p).2.1).1,
    ?_,e,fun h => e (coversBare _ _ h),?_,h,fun t => h (MIterator.simple t _)⟩
  · intro t p
    have z := ((signs _).mp p).1
    exact (by decide : B ≠ I) (Eq.trans (show B = t from z.1) (Eq.symm z.2))
  simp [M,body,handler,payload,P,Ty.liftAt,arg,B,I,
    Returning.eligible,Returning.vary,Returning.endsAt]

theorem exclusion {c r a f} (p : Has 0 [] c (.arr a M))
    (v : Has 0 [] r (Interaction.recursion M f)) : ¬ Algebra.Law M c r :=
  noRule okM safeM covered p v

end F17.SelectorReader.Carrier
