# Specialize the open computation law before closing the context

The step ignores the recursive call. The proof replaces g and preserves p. The weakening proof `more` comes from [Stream/Case](../../../formal/FrontierResearch/Stream/Case.lean#L71-L77).

````lean
import Ambient

namespace TLCA17.Open
open F17 Tm Algebra
open F17.CarrierAmplification.Continuation F17.FiniteSpecialisation.Relative

/-- Under the original term context, choose result type Z(S) and apply
    the generic step. Weakening preserves the free input at index 0. -/
theorem specialize {s c r} (law : Law s c r) :
    inverse c (decode s r) := by
  unfold Law at law
  have t := (Conv.betaTy _ (Z s)).symm.trans
    ((Conv.inst (Z s) (Conv.gen law)).trans (Conv.betaTy _ (Z s)))
  have u := replaceOne t (F17.CarrierAmplification.Continuation.step s)
  simp only [foldAt,under,putTy,tv,undoT,Ty.cancel,put,vv _ _ (Nat.le_refl 0),
    undoV,Nat.zero_lt_succ,if_true,ident,Ty.put] at u
  apply u.trans
  exact reduce s _

theorem more {k Γ t a} (h : Has k Γ t a) : Has (k+1) Γ t a := by
  induction h with
  | var q => exact .var q
  | app _ _ u v => exact .app u v
  | lam q _ u => exact .lam (Stream.larger q) u
  | inst _ q u => exact .inst u (Stream.larger q)
  | gen _ u => exact .gen u

theorem atDepth {m t} (h : Has 0 [] m t) (n : Nat) : Has n [] m t := by
  induction n with
  | zero => exact h
  | succ _ ih => exact more ih

theorem stepTyped {n s} (o : Ty.ok n s) (Γ : List Ty) :
    Has n Γ (F17.CarrierAmplification.Continuation.step s) (alg s (Z s)) := by
  have p := Has.inst ((atDepth genericTyped n).append Γ) o
  simpa [step,alg,Z,a,Ty.put,Ty.liftAt,lift_lift] using p

theorem decoder {n Γ s r} (o : Ty.ok n s)
    (h : Has n Γ r (Interaction.recursion s (Z a))) :
    Has n Γ (decode s r) (.arr s (Z s)) := by
  have zo : (Z s).ok n := ⟨⟨Ty.up o 0,Nat.zero_lt_succ n⟩,Nat.zero_lt_succ n⟩
  have t := Has.inst h zo
  have k : Has n Γ (inst r (Z s)) (.arr (alg s (Z s)) (.arr s (Z s))) := by
    simpa [alg,Z,a,Ty.put,Ty.liftAt,lift_lift s (Nat.le_refl 0)] using t
  exact .app k (stepTyped o Γ)

theorem noLaw {n Γ s c r} (o : Ty.ok n s) (g : wellFormed n Γ)
    (hc : Has n Γ c (.arr (Z s) s))
    (hr : Has n Γ r (Interaction.recursion s (Z a))) :
    ¬ Algebra.Law s c r := fun law =>
  noRetraction o g hc (decoder o hr) (specialize law)

end TLCA17.Open
````
