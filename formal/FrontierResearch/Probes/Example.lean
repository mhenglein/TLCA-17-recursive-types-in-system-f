import FrontierResearch.Probes.Bound

/-! The actual constructor defeated the single test. Two tests work,
even though both of the requested program types have inhabitants. -/
namespace F17.Probes.Example
open Tm Diagonal
open Diagonal.Iter (M C w)
open Interaction (recursion)

def alg := Ty.all (.arr (.arr (.var 0) M) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))
def applyArg := gen (lam (.arr (.var 0) (.var 1)) (lam (.var 0) (app (var 1) (var 0))))
def reader := gen (lam alg (lam M (app (inst (var 0) (.var 0)) applyArg)))

theorem typed : Has 0 [] reader (recursion M (.var 0)) := by
  have y : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have arg (Γ) : Has 1 Γ applyArg (Hidden.step (.var 0)) :=
    .gen (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
      (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl))))
  have a : alg.ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger Iter.ok _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  have x : Has 1 [M,alg] (var 0) M := .var rfl
  simp only [recursion,Stream.liftClosed Iter.ok]
  exact .gen (.lam a (.lam (Stream.larger Iter.ok) (.app (x.inst y) (arg _))))

theorem two :
    Has 0 [] C (.arr M M) ∧ Has 0 [] reader (recursion M (.var 0)) ∧
    atSite M false C ∧ ¬ admissible M w ∧ (tests M C).length = 2 ∧
    holds (big M w (tests M C)) M Tags.initial w ∧ ¬ Algebra.Law M C reader := by
  have g : allowed M := by
    simp [M,Hidden.M,MIterator.carrier,MIterator.body,MIterator.step,MIterator.stepBody,
      Ty.liftAt,allowed,Probes.check]
  exact ⟨Iter.typed,typed,Iter.control.2.2.1,Iter.failure,size _ _,
    constructorPasses rfl g Iter.typed,iterator Iter.typed typed⟩

end F17.Probes.Example
