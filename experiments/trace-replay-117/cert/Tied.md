# cert/Tied.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import SupportSplit
import Closure
import Bridge

/- Synchronize the ordinary term and the annotated closure at every
   selected argument, before any parity comparison. All children use the
   same projected stack, ordinary application and reception counter.
   A single consistent colouring at the cut works for all the children. -/
namespace Cut17.Tied
open F17 FirstPass R2Head R2Split Cut17.Saved
set_option maxHeartbeats 1400000

theorem smaller {s d l k c a w} (p : Pick s d l k c a w) : sizeOf c < sizeOf d := by
  induction p <;> simp <;> omega

mutual
inductive Link : Ty → FirstPass.Env → FirstPass.Env → FirstPass.V → Nat → Nat →
    Nat → (Nat → Bool) → List Ty → Tm → Ty → Prop where
  | head {d s t v i j n p Γ x h q l r Δ y rhs b} :
      Has j Γ x h → Unpack (FirstPass.erase v) x → Keeps d h →
      Γ[i]? = some h → Conv x (.var i) → Identifies (FirstPass.erase v) i →
      Clean p n v → Exec v (enter s j d) n q (.ref i (at0 t d)) l →
      Fit (at0 t d) l → Shape d j (drop l) →
      n ≤ q → Ext n p r → Stack r q l →
      Next Δ Γ → Exact (probes j d) x y → Has (j+width d) Δ y b →
      Exact (drop l) (.var i) rhs → Has (j+width d) Δ rhs b → Conv y rhs →
      (∀ k c a w, Pick (showEnv t) d (drop l) k c a w →
        Slot d s t i j q l r Δ rhs k c a w) →
      Link d s t v i j n p Γ x h
inductive Slot : Ty → FirstPass.Env → FirstPass.Env → Nat → Nat →
    Nat → Fs → (Nat → Bool) → List Ty → Tm → Nat → Ty → FirstPass.Env → P → Prop where
  | found {d s t i j q l r Δ rhs k c a w u m h} :
      l[k]? = some (F.arg u) → FirstPass.erase u = w →
      showEnv (through t l k) = a →
      Held (drop l) (.var i) rhs k m →
      Link c (through t l k) (through s (enter s j d) k) u (j+k) (j+width d) q r Δ m h →
      Slot d s t i j q l r Δ rhs k c a w
end

theorem couple {d s t v i j n p Γ x h}
    (a : Actual d (FirstPass.erase v) i j Γ x h)
    (record : Recorded d s t v i j n) (start : Clean p n v)
    (fuel : Nat) (bound : sizeOf d < fuel) : Link d s t v i j n p Γ x h := by
  induction fuel generalizing d s t v i j n p Γ x h with
  | zero => omega
  | succ fuel ih =>
    cases record with
    | @head _ _ _ _ _ _ _ q l _ _ _ _ _ _ run fit shape picks =>
      cases a with
      | @node _ _ _ _ _ _ _ z _ _ _ _ _ typed unpack keep decl eq _ ids hit _ _ _ ext send good recv final same children =>
        have projected : Hit (FirstPass.erase v) (probes j d) i (drop l) := by
          unfold probes
          rw [dropEnter base s]
          exact FirstPass.project run .done
        have matchStack : z = drop l := (R2Split.deterministic hit projected).2
        subst z
        obtain ⟨r,le,old,_,stack⟩ := noMerge run start enters
        refine .head typed unpack keep decl eq ids start run fit shape le old stack ext
          send good recv final same ?_
        intro k c a w pick
        have small := smaller pick
        cases picks k c a w pick with
        | @found _ _ _ _ _ _ _ _ _ _ u A B atK erased env fromT fromS sub =>
          subst A
          subst B
          subst w
          cases children _ _ _ _ _ pick with
          | found held av =>
            exact .found atK rfl env held
              (ih av sub (stack u (List.mem_of_getElem? atK)) (by omega))

theorem together {u v : Ty} {e d : Tm} (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) (p : Nat → Bool) :
    Link u base base (root u v e d) 0 1 0 p [u] (.app d (.app e (.var 0))) u := by
  obtain ⟨a,r⟩ := R2Split.total he hd raw
  exact couple a r (Saved.start _ _ _ _ p) (sizeOf u + 1) (by omega)

#print axioms together
end Cut17.Tied

namespace Cut17.Tied
open F17 F17.Stream CarrierAmplification CarrierAmplification.Continuation

/-- For this application it suffices to follow a single maximal chain,
    extended by the continuation binder. The raw proof of the open law
    supplies a synchronized tree without any transfer hypothesis. -/
def OneChain : Prop :=
  ∀ {s : Ty} {e d : Tm}, s.ok 0 →
    Has 0 [] e (.arr (Z s) s) → Has 0 [] d (.arr s (Z s)) →
    (∀ p, Link (Z s) FirstPass.base FirstPass.base (FirstPass.root (Z s) s e d)
      0 1 0 p [Z s] (.app d (.app e (.var 0))) (Z s)) →
    ∀ w ∈ paths s, (∀ a ∈ paths s, a ≤ w) →
      ∃ i, w ++ [i] ∈ paths (Z s) ∧ ∃ l : List (Nat × Nat),
        l.map Prod.snd ∈ paths s ∧ Itinerary (w ++ [i]) l

theorem sufficient (transfer : OneChain) {s : Ty} {c r : Tm}
    (o : s.ok 0) (hc : Has 0 [] c (.arr (Z s) s))
    (hr : Has 0 [] r (Interaction.recursion s (Z FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law s c r := by
  intro law
  have emb := Continuation.split o hc hr law
  obtain ⟨w,m,top⟩ := maximal s
  obtain ⟨i,_,l,mem,walk⟩ := transfer o hc emb.decode
    (together hc emb.decode emb.left) w m top
  exact (List.le_trans walk.follows.le (top _ mem)) (longer w i)

#print axioms sufficient
end Cut17.Tied

````
