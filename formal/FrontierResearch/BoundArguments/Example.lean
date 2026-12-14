import FrontierResearch.BoundArguments.Result
import FrontierResearch.Probes.Control
import FrontierResearch.ArbitraryCarrier.Cut
import FrontierResearch.FiniteSpecialisation.Check

/-! Use exactly the mixed type from C032. Keep the iterator step,
but replace each request for its extra field by the default answer. -/
namespace F17.BoundArguments.Example
open Tm Probes.Mixed
open FiniteSpecialisation

def skip (a : Ty) := gen (lam (.var 0) (lam (a.liftAt 0) (var 1)))
def send := lam (.var 0) (app (var 2) (var 0))
def clean := gen (lam ask (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (app (inst (var 4) (.var 0)) (skip (.var 0))) send) (var 0)))))
def call := lam N (app (inst (var 0) (.var 0)) clean)
def make := lam N (gen (lam Probes.Mixed.K
  (app (app (app (inst (var 0) N) (skip N)) call) (var 1))))
def useStep := gen (lam ask (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (inst (var 4) (.var 0)) send) (var 0)))))
def step := Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))
def run := gen (lam step (lam N (app (inst (var 0) (.var 0)) useStep)))

theorem typed : Has 0 [] make (.arr N N) ∧
    Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) :=
  ⟨Check.sound rfl,Check.sound rfl⟩

theorem iterate : ArbitraryCarrier.iterLaw N make run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under make) (var 0))
  let r := app (app (inst (var 1) (N.liftAt 0)) k) (var 0)
  exact (Check.norm 24 l).property.trans (Check.norm 24 r).property.symm

theorem quiet : ¬ exposed N 0 [] make := by
  simp [make,call,clean,send,skip,exposed,uses,localHead]

theorem marked : exposed N 0 [] C := by
  rw [C,exposed,exposed,exposed,exposed,uses]
  left
  rw [uses]; left
  rw [uses]; right
  unfold Probes.Mixed.read
  rw [uses,uses,uses,uses]
  left
  rw [uses]
  right
  exact ⟨Nat.zero_lt_succ 1,0,.arr Probes.Mixed.K (.var 0),rfl,Nat.zero_lt_succ 0,
    .var rfl,fun h => Bool.noConfusion (h.2 rfl)⟩
  all_goals simp

theorem form : Form true 0 [] make (.arr N N) := by
  apply Form.lam ok
  apply Form.gen
  apply Form.lam (show Ty.ok 1 Probes.Mixed.K by simp [Probes.Mixed.K,ask,Ty.ok])
  apply Form.atom
  let Γ := [Probes.Mixed.K,N]
  have h : Form false 1 Γ (var 0) Probes.Mixed.K := .var rfl
  have y := h.inst (a := N) (F17.Stream.larger ok)
  simp only [ask,Ty.put,Stream.liftClosed ok] at y
  simp only [List.map,Stream.liftClosed ok]
  refine Form.app (.app (.app y ?_) ?_) (.input rfl rfl)
  · exact .gen (.lam (by simp [Ty.ok]) (.lam (Diagonal.larger ok _) (.atom (.var rfl))))
  apply Form.lam (Diagonal.larger ok _)
  apply Form.atom
  have t : Form false 1 (N :: Γ) (var 0) N := .var rfl
  have j := t.inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [N,Probes.Mixed.K,ask,Ty.put,Ty.liftAt] at j
  refine .app j ?_
  apply Form.gen
  apply Form.lam (show Ty.ok 2 ask by simp [ask,Ty.ok])
  apply Form.lam (show Ty.ok 2 (.arr (.var 0) (.var 1)) by simp [Ty.ok])
  apply Form.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
  apply Form.atom
  let Δ := Ty.var 0 :: Ty.arr (.var 0) (.var 1) :: ask :: (N :: Γ).map (Ty.liftAt 0)
  have k : Form false 2 Δ (var 4) (Probes.Mixed.K.liftAt 0) := .var rfl
  have w := k.inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [ask,Ty.put,Ty.liftAt] at w
  refine .app (.app (.app w ?_) ?_) (.atom (.var rfl))
  · exact .gen (.lam (by simp [Ty.ok]) (.lam (by simp [Ty.ok,Ty.liftAt]) (.atom (.var rfl))))
  · exact .lam (by simp [Ty.ok]) (.atom (.app (.var rfl) (.atom (.var rfl))))

theorem originalIterates : ArbitraryCarrier.iterLaw N C run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under C) (var 0))
  let r := app (app (inst (var 1) (N.liftAt 0)) k) (var 0)
  exact (Check.norm 24 l).property.trans (Check.norm 24 r).property.symm

theorem separation :
    (¬ Probes.allowed N) ∧ (¬ Diagonal.check true N) ∧
    Has 0 [] make (.arr N N) ∧ Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧
    ArbitraryCarrier.iterLaw N make run ∧
    Has 0 [] reader (Interaction.recursion N (.var 0)) ∧
    (∀ f r, Has 0 [] r (Interaction.recursion N f) → ¬ Algebra.Law N make r) :=
  ⟨boundary.2.1,boundary.2.2.1,typed.1,typed.2,iterate,readerHas,
    fun _ _ z law => quiet (required ok boundary.2.2.2 boundary.1 form z law)⟩

end F17.BoundArguments.Example
