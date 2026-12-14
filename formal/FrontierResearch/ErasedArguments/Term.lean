import FrontierResearch.SwappedModels.Trace

/-! The term depends on its type, but not on the number of levels,
the plans, the encoder or the decoder. The extra free variables
are a polymorphic zero and one Boolean per domain depth. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open Tm

def omegaT := Ty.all (.var 0)
def two := Ty.all (.arr (.var 0) (.arr (.var 0) (.var 0)))

def choose (k r : Nat) (a : Ty) (x y : Tm) :=
  app (app (inst (var (k+(r+1))) a) x) y

def trim : Ty → Nat → Nat → Tm
  | .var i, _, _ => lam (.var i) (var 0)
  | .all b, k, r => lam (.all b) (gen (app (trim b (k+1) r) (inst (var 0) (.var 0))))
  | .arr a b, k, r =>
    let x := choose (k+2) (r+1) a (app (trim a (k+2) (r+1)) (var 0))
      (inst (var (k+2)) a)
    lam (.arr a b) (choose (k+1) r (.arr a b)
      (lam a (app (trim b (k+2) r) (app (var 1) x))) (var 0))

def ctx (Γ : List Ty) (k d : Nat) :=
  Γ[k]? = some omegaT ∧ ∀ r, r ≤ d → Γ[k+(r+1)]? = some two

theorem more {Γ k d} (h : ctx Γ k d) (u) :
    ctx (u::Γ) (k+1) d := by
  refine ⟨h.1,fun r p => ?_⟩
  rw [show k+1+(r+1) = (k+(r+1))+1 by omega]
  exact h.2 r p

theorem genCtx {Γ k d} (h : ctx Γ k d) :
    ctx (Γ.map (Ty.liftAt 0)) k d := by
  unfold ctx
  simp only [List.getElem?_map,h.1]
  exact ⟨rfl,fun r p => by rw [h.2 _ p]; rfl⟩

theorem chooseHas {k r d a x y Γ j} (h : ctx Γ k d) (l : r ≤ d)
    (o : Ty.ok j a) (p : Has j Γ x a) (q : Has j Γ y a) :
    Has j Γ (choose k r a x y) a :=
  .app (.app (.inst (b := .arr (.var 0) (.arr (.var 0) (.var 0)))
    (.var (h.2 _ l)) o) p) q

theorem underVar (u : Ty) (k : Nat) :
    Ty.put k (.var k) (Ty.liftAt (k+1) u) = u := by
  induction u generalizing k with
  | var i =>
    by_cases l : i < k
    · simp [Ty.put,Ty.liftAt,l,show i < k+1 by omega]
    by_cases e : i = k
    · subst i; simp [Ty.put,Ty.liftAt]
    simp [Ty.put,Ty.liftAt,show ¬ i < k+1 by omega,show ¬ i+1 < k by omega,
      show i+1 ≠ k by omega]
  | arr a b f g => simp [Ty.put,Ty.liftAt,f,g]
  | all b h =>
    rw [Ty.liftAt,Ty.put,show Ty.liftAt 0 (.var k) = .var (k+1) by rfl,h]

theorem trimHas {u : Ty} {j k r d Γ} (o : u.ok j) (h : ctx Γ k d)
    (l : r + depth u ≤ d) : Has j Γ (trim u k r) (.arr u u) := by
  induction u generalizing j k r Γ with
  | var i => exact .lam o (.var rfl)
  | all b ih =>
    apply Has.lam o
    apply Has.gen
    apply Has.app (ih o (genCtx (more h _)) l)
    have v := Has.inst (n := j+1) (Γ := ((Ty.all b)::Γ).map (Ty.liftAt 0))
      (b := b.liftAt 1) (Has.var (i := 0) rfl) (a := .var 0) (Nat.zero_lt_succ _)
    rwa [underVar] at v
  | arr a b f g =>
    rw [depth] at l
    have m := more h (.arr a b)
    have z := more m a
    refine .lam o (chooseHas m (by omega) o (.lam o.1 ?_) (.var rfl))
    apply Has.app (g o.2 z (by omega))
    refine .app (.var (i := 1) rfl) (chooseHas z (by omega) o.1
      (.app (f o.1 z (by omega)) (.var rfl)) ?_)
    exact Has.inst (b := .var 0) (.var z.1) o.1

def params (t : Ty) := omegaT :: List.replicate (depth t+1) two

theorem program {t : Ty} (o : t.ok 0) :
    Has 0 (params t) (trim t 0 0) (.arr t t) := by
  refine trimHas (d := depth t) o ⟨rfl,fun i p => ?_⟩ (by omega)
  simp [params,show i < depth t + 1 by omega]

end F17.ErasedArguments
