import FrontierResearch.LiteralTest.Equivalence

namespace F17.Layered.LiteralTest
open Pure.Model
open Tags (Can ap absD bot cb cp codes initial constFin closedAbs eval)
open Diagonal (code key other differs base)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (N closedN)
open F17.Layered.Rows

open CombinedCalls (trial fits)
open Tm

/-- The same test passes at bottom and fails at every trial used for
combined calls. It passes for each actual output covered by that proof. -/
theorem examples (j) :
    passes id bot ty (raw N term) ∧
    ¬ passes id ((trial j).probe 0) ty (raw N term) :=
  ⟨(equivalence cb).2 (Rows.basic _ _ _ _ _),
   fun h => Rows.outside (fits j) _ 0 (necessary ((trial j).closed 0) h)⟩

theorem afterAdmission {m} (p : CombinedCalls.Expr m (.var 3)) :
    passes id (CombinedCalls.Family.output m) ty (raw N term) :=
  sufficient (CombinedCalls.Family.passes p) _ _ typed

/-- A β-normal expression of type A using literal N without mentioning n:
((p[N] (p[Z] z))[A] h). Its upper value is bottom if p is bottom. -/
def normalA := app (inst
    (app (inst (var 10) N) (app (inst (var 10) (.var 1)) (var 3))) (.var 3)) (var 9)

theorem normalControl :
    Has 4 ΓD normalA (.var 3) ∧ CombinedCalls.outside 4 normalA = false ∧
    ∀ ξ ζ ρ s, ρ 10 = bot → val normalA ξ ζ ρ s = bot := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,rfl,?_⟩
  intro ξ ζ ρ s h
  simp only [normalA,val,h,run,Tags.apBot]

/-- Contracting the final η-redex leaves q[N] as the whole body. -/
def short := Tm.gen (.gen (.lam arg (.inst (.var 0) N)))

theorem contracted : Has 0 [] short ty ∧ Conv term short :=
  ⟨FiniteSpecialisation.Check.sound rfl,
    .gen (.gen (.lam arg (.eta (.arr N (.var 1)) (.inst (.var 0) N))))⟩

theorem shortTest {R v} (cv : Closed v) :
    passes R v ty (raw N short) ↔ passes R v N v := by
  have eq : raw N term = raw N short :=
    Layered.sound contracted.2 (Diagonal.valid _) ce ce ce
  rw [← eq]
  exact equivalence cv

theorem readyTest {R v} (cv : Closed v) :
    passes R v ty (raw N short) ↔ Rows.ready (Rows.policy R v) := by
  refine ⟨fun h => Rows.readyAt ((shortTest cv).mp h),fun h => ?_⟩
  have initialOK : Rows.choices (Rows.policy R v) (base N) Stream.Raw.empty initial seed init :=
    fun _ => ⟨0,.var 0,rfl,rfl,Rows.other _ _ _⟩
  exact Rows.typing (fun p => p.1) h contracted.1 (Diagonal.legalBase _) initialOK .nil
    ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩ (by intro i a h; simp at h)

end F17.Layered.LiteralTest
