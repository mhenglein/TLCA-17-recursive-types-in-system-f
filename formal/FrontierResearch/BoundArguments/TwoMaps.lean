import FrontierResearch.BoundArguments.Example
import FrontierResearch.Joins.Transfer

/-! The second domain of J returns B through X. It is neither the
variable B nor a type using B only negatively. -/
namespace F17.BoundArguments.TwoMaps
open Tm FiniteSpecialisation
open Example (send step)

def J := Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr (.arr (.var 1) (.var 0))
  (.arr (.var 0) (.var 0))))
def handler := Ty.all (.arr J (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1))))
def N := Ty.all (.arr handler (.var 0))

theorem ok : N.ok 0 := by simp [N,handler,J,Ty.ok]

theorem shape : Diagonal.bare N ∧ ¬ Probes.allowed N ∧ ¬ Diagonal.check true N ∧
    (∀ m, ¬ Joins.check m true handler) := by
  simp [N,handler,J,Diagonal.bare,Probes.allowed,Probes.check,Diagonal.check,
    Diagonal.safe,Joins.check,Joins.direct,Instances.sign,Ty.ok]

def field (t : Ty) (v : Tm) := gen (lam (.arr (.var 0) (t.liftAt 0))
  (lam (.arr (t.liftAt 0) (.var 0)) (lam (.var 0) v)))
def via := field (.var 0) (app (var 1) (app (var 2) (var 0)))
def clean := gen (lam J (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (app (inst (var 4) (.var 0)) via) send) (var 0)))))
def call := lam N (app (inst (var 0) (.var 0)) clean)
def make := lam N (gen (lam handler
  (app (app (app (inst (var 0) N) (field N (var 0))) call) (var 1))))
def useStep := gen (lam J (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (inst (var 4) (.var 0)) send) (var 0)))))
def run := gen (lam step (lam N (app (inst (var 0) (.var 0)) useStep)))
def ignoreStep := gen (lam J (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (var 1) (var 0)))))
def full := gen (lam (.all (.arr (.arr (.var 0) N) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))) (lam N (app (inst (var 0) (.var 0)) ignoreStep)))

theorem types : Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧
    Has 0 [] full (Interaction.recursion N (.var 0)) :=
  ⟨Check.sound rfl,Check.sound rfl⟩

theorem iterate : ArbitraryCarrier.iterLaw N make run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under make) (var 0))
  let r := app (app (inst (var 1) (N.liftAt 0)) k) (var 0)
  exact (Check.norm 24 l).property.trans (Check.norm 24 r).property.symm

theorem quiet : ¬ exposed N 0 [] make := by
  simp [make,call,clean,field,via,send,exposed,uses,localHead]

theorem form : Form true 0 [] make (.arr N N) := by
  apply Form.lam ok
  apply Form.gen
  apply Form.lam (show Ty.ok 1 handler by simp [handler,J,Ty.ok])
  apply Form.atom
  let Γ := [handler,N]
  have h : Form false 1 Γ (var 0) handler := .var rfl
  have y := h.inst (a := N) (F17.Stream.larger ok)
  simp only [J,Ty.put,Stream.liftClosed ok] at y
  simp only [List.map,Stream.liftClosed ok]
  refine Form.app (.app (.app y ?_) ?_) (.input rfl rfl)
  · refine .gen (.lam ?_ (.lam ?_ (.lam (by simp [Ty.ok]) (.atom (.var rfl)))))
    · exact ⟨Nat.zero_lt_succ _,Diagonal.larger ok _⟩
    · exact ⟨Diagonal.larger ok _,Nat.zero_lt_succ _⟩
  apply Form.lam (Diagonal.larger ok _)
  apply Form.atom
  have t : Form false 1 (N :: Γ) (var 0) N := .var rfl
  have j := t.inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [N,handler,J,Ty.put,Ty.liftAt] at j
  refine .app j ?_
  apply Form.gen
  apply Form.lam (show Ty.ok 2 J by simp [J,Ty.ok])
  apply Form.lam (show Ty.ok 2 (.arr (.var 0) (.var 1)) by simp [Ty.ok])
  apply Form.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
  apply Form.atom
  let Δ := Ty.var 0 :: Ty.arr (.var 0) (.var 1) :: J :: (N :: Γ).map (Ty.liftAt 0)
  have k : Form false 2 Δ (var 4) (handler.liftAt 0) := .var rfl
  have w := k.inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [J,Ty.put,Ty.liftAt] at w
  refine .app (.app (.app w ?_) ?_) (.atom (.var rfl))
  · refine .gen (.lam ?_ (.lam ?_ (.lam (by simp [Ty.ok]) ?_)))
    · simp [Ty.ok,Ty.liftAt]
    · simp [Ty.ok,Ty.liftAt]
    exact .atom (.app (.var rfl) (.atom (.app (.var rfl) (.atom (.var rfl)))))
  exact .lam (by simp [Ty.ok]) (.atom (.app (.var rfl) (.atom (.var rfl))))

theorem separation :
    (∀ m, ¬ Joins.check m true handler) ∧
    Has 0 [] make (.arr N N) ∧ Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧
    ArbitraryCarrier.iterLaw N make run ∧ Has 0 [] full (Interaction.recursion N (.var 0)) ∧
    (∀ f r, Has 0 [] r (Interaction.recursion N f) → ¬ Algebra.Law N make r) :=
  ⟨shape.2.2.2,form.typed,types.1,iterate,types.2,
    fun _ _ z law => quiet (required ok rfl shape.1 form z law)⟩

end F17.BoundArguments.TwoMaps
