import FrontierResearch.LinkedCalls.Result

/-! A genuine iterator with the old pair of sites in the wrong order. -/
namespace F17.LinkedCalls.Separate
open Tm Diagonal BoundArguments FiniteSpecialisation
open BoundArguments.Example (step send)

/-- At D, field = ∀B.(∀Y.(D→Y)→Y)→B→B. -/
def consumer := Ty.all (.arr (.arr (.var 2) (.var 0)) (.var 0))
def field := Ty.all (.arr consumer (.arr (.var 0) (.var 0)))
def handler := Ty.arr field step
def N := Ty.all (.arr handler (.var 0))

def early := gen (lam consumer (lam (.var 0)
  (app (inst (var 1) (.var 0)) (lam (.var 1) (var 1)))))
def again := lam field (gen (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (inst (app (var 4) (gen (lam (consumer.liftAt 1) (lam (.var 0) (var 0)))))
    (.var 0)) send) (var 0)))))
def later := lam N (app (inst (var 0) (.var 0)) again)
def make := lam N (gen (lam handler
  (app (app (inst (app (var 0) early) N) later) (var 1))))
def adapt := lam field (gen (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (inst (var 4) (.var 0)) send) (var 0)))))
def run := gen (lam step (lam N (app (inst (var 0) (.var 0)) adapt)))
def full := gen (lam (.all (.arr (.arr (.var 0) N) (.arr (.arr (.var 0) (.var 1))
  (.arr (.var 0) (.var 1))))) (lam N (app (inst (var 0) (.var 0))
    (lam field (gen (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
      (app (var 1) (var 0)))))))))

theorem ok : N.ok 0 := by simp [N,handler,step,field,consumer,Ty.ok]

theorem boundary : bare N ∧ ¬ Probes.allowed N ∧ ¬ Diagonal.check true N := by
  simp [N,handler,step,field,consumer,bare,Probes.allowed,Probes.check,Diagonal.check,
    safe,Instances.sign,Ty.ok]

theorem typed : Has 0 [] make (.arr N N) ∧ Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧
    Has 0 [] full (Interaction.recursion N (.var 0)) :=
  ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl⟩

theorem iterate : ArbitraryCarrier.iterLaw N make run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under make) (var 0))
  let r := app (app (inst (var 1) (N.liftAt 0)) k) (var 0)
  exact (Check.norm 24 l).property.trans (Check.norm 24 r).property.symm

theorem sites : atSite N false make ∧ exposed N 0 [] make := by
  constructor
  · unfold atSite make
    rw [contains,contains,contains,contains]; left
    rw [contains]; left
    rw [contains]; right
    have h : Has 1 [handler,N] (app (var 0) early) step := Check.sound rfl
    refine ⟨_,h,⟨by simp [N],base N,legalBase N,literal ok _⟩,by simp,?_⟩
    simp [safe,Instances.sign]
  · rw [make,exposed,exposed,exposed,exposed,uses]; left
    rw [uses]; left
    rw [uses]; left
    rw [uses]; right
    rw [early,uses,uses,uses,uses]; left
    rw [uses]; right
    exact ⟨Nat.lt_succ_self 1,0,.arr (.arr (.var 2) (.var 0)) (.var 0),
      rfl,Nat.zero_lt_succ 0,.var rfl,fun y => Bool.noConfusion (y.2 rfl)⟩
    all_goals simp

theorem apart : ¬ linked N make := by
  simp [linked,make,early,later,again,send,find,pair,chain,uses,localHead,critical,pattern]

theorem form : Form true 0 [] make (.arr N N) := by
  apply Form.lam ok
  apply Form.gen
  simp only [List.map,Stream.liftClosed ok]
  apply Form.lam (show Ty.ok 1 handler by simp [handler,field,consumer,step,Ty.ok])
  apply Form.atom
  let Γ := [handler,N]
  have pre : Form true 1 Γ early field := by
    apply Form.gen
    apply Form.lam (show Ty.ok 2 consumer by simp [consumer,Ty.ok])
    apply Form.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
    apply Form.atom
    have z : Form false 2 (.var 0 :: consumer :: Γ.map (Ty.liftAt 0)) (var 1) consumer := .var rfl
    have v := z.inst (a := .var 0) (Nat.zero_lt_succ _)
    simp only [Ty.put] at v
    exact .app v (.lam (by simp [Ty.ok]) (.atom (.var rfl)))
  have h : Form false 1 Γ (app (var 0) early) step := .app (.var rfl) pre
  have y := h.inst (a := N) (F17.Stream.larger ok)
  simp only [Ty.put] at y
  refine .app (.app y ?_) (.input rfl rfl)
  apply Form.lam (Diagonal.larger ok _)
  apply Form.atom
  have t : Form false 1 (N :: Γ) (var 0) N := .var rfl
  have j := t.inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [N,handler,field,consumer,step,Ty.put,Ty.liftAt] at j
  refine .app j ?_
  apply Form.lam (show Ty.ok 1 field by simp [field,consumer,Ty.ok])
  apply Form.gen
  apply Form.lam (show Ty.ok 2 (.arr (.var 0) (.var 1)) by simp [Ty.ok])
  apply Form.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
  apply Form.atom
  let Δ := Ty.var 0 :: Ty.arr (.var 0) (.var 1) :: (field :: N :: Γ).map (Ty.liftAt 0)
  have g : Form false 2 Δ (var 4) (handler.liftAt 0) := .var rfl
  have q : Form true 2 Δ (gen (lam (consumer.liftAt 1) (lam (.var 0) (var 0)))) (field.liftAt 0) :=
    .gen (.lam (by simp [consumer,Ty.liftAt,Ty.ok]) (.lam (by simp [Ty.ok]) (.atom (.var rfl))))
  have w := (g.app q).inst (a := .var 0) (Nat.zero_lt_succ _)
  simp only [Ty.put,Ty.liftAt] at w
  exact .app (.app w (.lam (by simp [Ty.ok]) (.atom (.app (.var rfl) (.atom (.var rfl))))))
    (.atom (.var rfl))

theorem separation :
    Has 0 [] make (.arr N N) ∧ Form true 0 [] make (.arr N N) ∧
    Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧ ArbitraryCarrier.iterLaw N make run ∧
    Has 0 [] full (Interaction.recursion N (.var 0)) ∧
    atSite N false make ∧ exposed N 0 [] make ∧ ¬ linked N make ∧
    (∀ f r, Has 0 [] r (Interaction.recursion N f) → ¬ Algebra.Law N make r) :=
  ⟨typed.1,form,typed.2.1,iterate,typed.2.2,sites.1,sites.2,apart,
    fun _ _ hr law => apart (convertible ok boundary.1 typed.1 hr law form .refl)⟩

end F17.LinkedCalls.Separate
