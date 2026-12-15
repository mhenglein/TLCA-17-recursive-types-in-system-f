# cert/NumberedTree.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Numbered
import Tied

/- Adapt Tied.couple from the support packet. Retain the two endpoint
   environments and their W/Has proofs and decorate the very same Exec.
   The numbered deck at a head is chosen before any demand for a child. -/
namespace Cut17.Numbered
open F17 FirstPass R2Head R2Split Cut17.Saved
set_option maxHeartbeats 1800000

mutual
inductive Tree : Ty → FirstPass.Env → FirstPass.Env → (v : FirstPass.V) → Nat → Nat →
    Nat → (Nat → Bool) → List Ty → Tm → Ty → Nat → List Event → D v → Prop where
  | head {d s t v i j n p Γ x h q l r Δ y rhs b startB past nextB hist occ} {seed : D v} {deck : Deck l} :
      Safe s → Atomic s → Safe t → Atomic t → showEnv s = showEnv t → W v (at0 s d) →
      Has j Γ x h → Unpack (FirstPass.erase v) x → Keeps d h →
      Γ[i]? = some h → Conv x (.var i) → Identifies (FirstPass.erase v) i →
      Clean p n v → Run (z:=.ref i (at0 t d)) n startB past q nextB hist seed (entry s j d) (.ref occ) deck →
      Fit (at0 t d) l → Shape d j (drop l) →
      n ≤ q → Ext n p r → Stack r q l →
      Next Δ Γ → Exact (probes j d) x y → Has (j+width d) Δ y b →
      Exact (drop l) (.var i) rhs → Has (j+width d) Δ rhs b → Conv y rhs →
      (∀ k c a w, Pick (showEnv t) d (drop l) k c a w →
        Branch d s t i j q l r Δ rhs k c a w nextB hist deck) →
      Tree d s t v i j n p Γ x h startB past seed
inductive Branch : Ty → FirstPass.Env → FirstPass.Env → Nat → Nat →
    Nat → (l : Fs) → (Nat → Bool) → List Ty → Tm → Nat → Ty → FirstPass.Env → P → Nat → List Event → Deck l → Prop where
  | found {d s t i j q l r Δ rhs k c a w nextB hist u m h} {deck : Deck l} {label : D u} :
      Selected deck k label →
      l[k]? = some (F.arg u) → FirstPass.erase u = w →
      showEnv (through t l k) = a →
      Held (drop l) (.var i) rhs k m →
      Tree c (through t l k) (through s (enter s j d) k) u (j+k) (j+width d) q r Δ m h nextB hist label →
      Branch d s t i j q l r Δ rhs k c a w nextB hist deck
end

theorem numbered {d s t v i j n p Γ x h}
    (a : Actual d (FirstPass.erase v) i j Γ x h)
    (record : Recorded d s t v i j n) (start : Clean p n v)
    (startB : Nat) (past : List Event) (seed : D v)
    (fuel : Nat) (bound : sizeOf d < fuel) : Tree d s t v i j n p Γ x h startB past seed := by
  induction fuel generalizing d s t v i j n p Γ x h startB past with
  | zero => omega
  | succ fuel ih =>
    cases record with
    | @head _ _ _ _ _ _ _ q l ss as' st at' agree wv run fit shape picks =>
      cases a with
      | @node _ _ _ _ _ _ _ z _ _ _ _ _ typed unpack keep decl eq _ ids hit _ _ _ ext send good recv final same children =>
        have projected : Hit (FirstPass.erase v) (probes j d) i (drop l) := by
          unfold probes
          rw [dropEnter base s]
          exact FirstPass.project run .done
        have matchStack : z = drop l := (R2Split.deterministic hit projected).2
        subst z
        obtain ⟨r,le,old,_,stack⟩ := noMerge run start enters
        obtain ⟨nextB,hist,head,deck,num⟩ := liftRun run startB past seed (entry s j d)
        cases head with
        | ref occ =>
         refine .head ss as' st at' agree wv typed unpack keep decl eq ids start num fit shape le old stack ext
           send good recv final same ?_
         intro k c a w pick
         have small := Tied.smaller pick
         cases picks k c a w pick with
         | @found _ _ _ _ _ _ _ _ _ _ u A B atK erased env fromT fromS sub =>
           subst A
           subst B
           subst w
           cases children _ _ _ _ _ pick with
           | found held av =>
             obtain ⟨label,sel⟩ := choose deck atK
             exact .found sel atK rfl env held
               (ih av sub (stack u (List.mem_of_getElem? atK)) nextB hist label (by omega))

theorem fromRaw {u v : Ty} {e d : Tm} (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) (p : Nat → Bool) :
    Tree u base base (root u v e d) 0 1 0 p [u] (.app d (.app e (.var 0))) u 1 [] (start u v e d) := by
  obtain ⟨a,r⟩ := R2Split.total he hd raw
  exact numbered a r (Saved.start _ _ _ _ p) 1 [] _ (sizeOf u + 1) (by omega)


#print axioms fromRaw
end Cut17.Numbered

namespace Cut17.Numbered
open F17 F17.Stream CarrierAmplification CarrierAmplification.Continuation

/-- Only one tree, one maximal word and its continuation extension
    are needed. The assumed output is still a proof obligation. -/
def Needed : Prop :=
  ∀ {s : Ty} {e d : Tm}, s.ok 0 →
    Has 0 [] e (.arr (Z s) s) → Has 0 [] d (.arr s (Z s)) →
    Tree (Z s) FirstPass.base FirstPass.base (FirstPass.root (Z s) s e d)
      0 1 0 (fun _ => false) [Z s] (.app d (.app e (.var 0))) (Z s) 1 []
      (start (Z s) s e d) →
    ∃ w ∈ paths s, (∀ a ∈ paths s, a ≤ w) ∧
      ∃ i, w ++ [i] ∈ paths (Z s) ∧ ∃ l : List (Nat × Nat),
        l.map Prod.snd ∈ paths s ∧ Itinerary (w ++ [i]) l

theorem sufficient (transfer : Needed) {s : Ty} {c r : Tm}
    (o : s.ok 0) (hc : Has 0 [] c (.arr (Z s) s))
    (hr : Has 0 [] r (Interaction.recursion s (Z FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law s c r := by
  intro law
  have emb := Continuation.split o hc hr law
  obtain ⟨w,_,top,i,_,l,mem,walk⟩ := transfer o hc emb.decode
    (fromRaw hc emb.decode emb.left (fun _ => false))
  exact (List.le_trans walk.follows.le (top _ mem)) (longer w i)

#print axioms sufficient
end Cut17.Numbered

namespace Cut17.Numbered
open F17 FirstPass

/-- The replay premise is inhabited for ordinary identity retractions. -/
theorem identityTree (s : Ty) (hs : s.ok 0) (p : Nat → Bool) :
    let idS : Tm := .lam s (.var 0)
    Tree s base base (root s s idS idS) 0 1 0 p [s]
      (.app idS (.app idS (.var 0))) s 1 [] (start s s idS idS) := by
  have hi : Has 0 [] (.lam s (.var 0)) (.arr s s) := .lam hs (.var rfl)
  exact fromRaw hi hi (.trans (.beta _ _ _) (.beta s (.var 0) (.var 0))) p

/-- A repeated use can never select the other label from an equal
    pair of references. Indices are frame positions, including types. -/
theorem unique {l x k} {deck : Deck l} {a b : D x}
    (h : Selected deck k a) (g : Selected deck k b) : a = b := by
  induction h with
  | here => cases g; rfl
  | _ _ ih => cases g; apply ih; assumption

def two : Deck [.arg (.ref 0 (.ext 0)),.arg (.ref 0 (.ext 0))] :=
  .arg (.ref 7) (.arg (.ref 9) .nil)

example : Selected (x:=.ref 0 (.ext 0)) two 0 (.ref 7) ∧ Selected (x:=.ref 0 (.ext 0)) two 1 (.ref 9) := ⟨.here,.arg .here⟩

example : ¬ Selected (x:=.ref 0 (.ext 0)) two 1 (.ref 7) := by
  intro h
  have e := unique h (show Selected (x:=.ref 0 (.ext 0)) two 1 (.ref 9) from .arg .here)
  cases e

#print axioms identityTree
#print axioms unique
end Cut17.Numbered

````
