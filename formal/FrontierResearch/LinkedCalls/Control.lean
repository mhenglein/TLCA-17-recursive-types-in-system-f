import FrontierResearch.LinkedCalls.Mixed
import FrontierResearch.Joins.Bound

namespace F17.LinkedCalls.Control
open Tm Probes.Mixed BoundArguments FiniteSpecialisation
open BoundArguments.Example (send run)

def forward := gen (lam (.var 0) (lam (.var 1)
  (app (app (inst (var 4) (.var 0)) (var 1)) (var 0))))
def expand := gen (lam ask (lam (.arr (.var 0) (.var 1)) (lam (.var 0)
  (app (app (app (inst (var 4) (.var 0)) forward) send) (var 0)))))
def call := lam N (app (inst (var 0) (.var 0)) expand)
def make := lam N (gen (lam Probes.Mixed.K
  (app (app (app (inst (var 0) N) Probes.Mixed.read) call) (var 1))))

theorem contract : Conv make C := by
  have fw : Conv forward (var 2) := by
    have a := Conv.eta (.var 1) (app (inst (var 3) (.var 0)) (var 0))
    have b := Conv.eta (.var 0) (inst (var 2) (.var 0))
    exact .trans (.gen (.trans (.lam _ a) b)) (.etaTy (var 2))
  have ex : Conv expand (var 1) := by
    let f := inst (var 1) (.var 0)
    have a := Conv.eta (.var 0) (app (app (inst (var 3) (.var 0)) (var 1)) (var 0))
    have b := Conv.eta (.arr (.var 0) (.var 1)) (app (inst (var 2) (.var 0)) (var 0))
    have c := Conv.eta ask f
    have y : Conv send (var 1) := Conv.eta (.var 0) (var 1)
    refine .trans (.gen (.lam _ (.lam _ (.lam _ (.app (.app (.app .refl fw) y) .refl))))) ?_
    exact .trans (.gen (.trans (.lam _ (.trans (.lam _ a) b)) c)) (.etaTy (var 1))
  exact .lam _ (.gen (.lam _ (.app (.app .refl (.lam _ (.app .refl ex))) .refl)))

theorem iterate : ArbitraryCarrier.iterLaw N make run := by
  let k := Algebra.foldAt run
  let l := app k (app (Algebra.under make) (var 0))
  let r := app (app (inst (var 1) (N.liftAt 0)) k) (var 0)
  exact (Check.norm 24 l).property.trans (Check.norm 24 r).property.symm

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
  · apply Form.gen
    apply Form.lam (show Ty.ok 2 (.var 0) from Nat.zero_lt_succ _)
    apply Form.lam (Diagonal.larger ok _)
    apply Form.atom
    have c : Form false 2 (N :: .var 0 :: Γ.map (Ty.liftAt 0)) (var 0) N := .var rfl
    have m := c.inst (a := .var 0) (Nat.zero_lt_succ _)
    simp only [N,Probes.Mixed.K,ask,Ty.put,Ty.liftAt] at m
    refine .app m ?_
    apply Form.gen
    apply Form.lam (show Ty.ok 3 ask by simp [ask,Ty.ok])
    apply Form.lam (show Ty.ok 3 (.arr (.var 0) (.var 1)) by simp [Ty.ok])
    exact .lam (Nat.zero_lt_succ _) (.atom (.var rfl))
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
  · apply Form.gen
    apply Form.lam (show Ty.ok 3 (.var 0) from Nat.zero_lt_succ _)
    apply Form.lam (show Ty.ok 3 (.var 1) by simp [Ty.ok])
    apply Form.atom
    let Θ := Ty.var 1 :: Ty.var 0 :: Δ.map (Ty.liftAt 0)
    have e : Form false 3 Θ (var 4) (ask.liftAt 0) := .var rfl
    have v := e.inst (a := .var 0) (Nat.zero_lt_succ _)
    simp only [Ty.put,Ty.liftAt] at v
    exact .app (.app v (.atom (.var rfl))) (.atom (.var rfl))
  · exact .lam (by simp [Ty.ok]) (.atom (.app (.var rfl) (.atom (.var rfl))))

open Diagonal

theorem actual : find (live N (start N make)) 0 [] make := by
  have e : start N make = w := congrArg (fun y => Tags.ap y Tags.bot)
    (Diagonal.sound contract (valid (base N)) Stream.Raw.valid)
  apply Classical.byContradiction
  intro no
  have u := Diagonal.unique boundary.1
  have p := constructor ok form
    (noExternal (fun a g => (u a g).symm ▸ bound ok) _ _ _) no
  rw [e] at p
  exact Mixed.failsAll p

/-- No second carrier match in any argument after the first. -/
def nested (n : Ty) : Places := fun k Γ f x =>
  chain n k Γ f ∧ contains (critical n false) k Γ x

theorem shallow : ¬ find (nested N) 0 [] make := by
  simp [make,call,expand,forward,send,Probes.Mixed.read,constant,find,nested,chain,contains,
    critical,pattern]

theorem separation :
    Form true 0 [] make (.arr N N) ∧ Has 0 [] run (ArbitraryCarrier.iterator N (.var 0)) ∧
    ArbitraryCarrier.iterLaw N make run ∧ Has 0 [] reader (Interaction.recursion N (.var 0)) ∧
    find (live N (start N make)) 0 [] make ∧ linked N make ∧
    (¬ find (nested N) 0 [] make) ∧
    (∀ f r, Has 0 [] r (Interaction.recursion N f) → ¬ Algebra.Law N make r) :=
  ⟨form,BoundArguments.Example.typed.2,iterate,readerHas,actual,
    map (fun _ _ _ _ => live.pair) actual,shallow,fun _ _ hr => Joins.mixed form.typed hr⟩

end F17.LinkedCalls.Control
