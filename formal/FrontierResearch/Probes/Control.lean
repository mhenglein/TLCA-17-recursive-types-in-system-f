import FrontierResearch.Probes.Failure

namespace F17.Probes.Mixed
open Tm Diagonal
open Interaction (recursion)
open Tags (initial)

def alg := Ty.all (.arr (.arr (.var 0) N) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))
def applyArg := gen (lam ask (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (var 1) (var 0)))))
def reader := gen (lam alg (lam N (app (inst (var 0) (.var 0)) applyArg)))

theorem readerHas : Has 0 [] reader (recursion N (.var 0)) := by
  have arg (Γ) : Has 1 Γ applyArg K :=
    .gen (.lam (by simp [ask,Ty.ok]) (.lam ⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
      (.lam (Nat.zero_lt_succ _) (.app (.var rfl) (.var rfl)))))
  have a : alg.ok 1 :=
    ⟨⟨Nat.zero_lt_succ _,Diagonal.larger ok _⟩,⟨Nat.zero_lt_succ _,Nat.lt_succ_self _⟩,
      Nat.zero_lt_succ _,Nat.lt_succ_self _⟩
  simp only [recursion,Stream.liftClosed ok]
  exact .gen (.lam a (.lam (Stream.larger ok) (.app (runN (.var rfl)) (arg _))))

/-- The very same C works for arbitrarily many fresh tests. -/
theorem arbitrary (m : Nat) :
    let l := supply (bound N C) m
    l.length = m+1 ∧ l.Nodup ∧ good l ∧
    (∀ i ∈ l, holds (small N w l i) N initial w) ∧ ¬ holds (big N w l) N initial w := by
  let l := supply (bound N C) m
  have g : good l := fun _ v => ⟨(properties v).1,(properties v).2.2.2.1⟩
  exact ⟨size _ _,distinct _ _,g,fun _ v => one rfl typed v,fails g⟩

end F17.Probes.Mixed
