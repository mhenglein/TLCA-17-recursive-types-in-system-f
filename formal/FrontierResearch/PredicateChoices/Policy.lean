import FrontierResearch.PredicateChoices.Menu

/-! Keep the permission at the private labels explicit. Other changes
of fresh menus are allowed. -/
namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can ap cp)
open ArbitraryCarrier (label legalLabel injective)

def allow (d : Nat) (K : Matrix) : Nat → Can → Prop
  | 0, q => q = full ∨ ∃ A z, K A z ∧ q = terminal d A z
  | r+1, q => ∃ A, q = U d (r+1) A

def exactLabels (W : Policy) (d : Nat) (K : Matrix) :=
  ∀ r q, W (tag d r) q ↔ allow d K r q

def policy (d : Nat) (K : Matrix) : Policy :=
  fun i q => ∀ r, i = tag d r → allow d K r q

theorem prepared (d K) : exactLabels (policy d K) d K := by
  intro r q
  refine ⟨fun h => h r rfl,?_⟩
  intro h i e
  have g : r = i := by
    have a := injective e
    omega
  exact g ▸ h

theorem legal (d r) : (tag d r).ok 0 := legalLabel _

theorem width (d r) : Probes.width (tag d r) = d+r+2 := by
  simp only [tag,label,Probes.width,(Probes.shape _).2.2.2]

theorem ordinary (d K t) (p : Probes.width t ≤ d+1) : ∀ q, policy d K t q := by
  intro q i e
  rw [e,width] at p
  omega

theorem openAt (d K n) : ∀ q, policy d K (other n) q := by
  apply ordinary
  unfold other
  split <;> simp [I,vv,Probes.width]

theorem free (d K) : ∀ q, policy d K vv q :=
  ordinary d K vv (Nat.zero_le _)

theorem wide {e r} (d) (a : Probes.limit e ≤ d) (b : Probes.limit r ≤ d)
    (i) : CarrierAmplification.wide e r (tag d i) := by
  refine ⟨legal _ _,Diagonal.unique ?_,?_,?_⟩
  · exact ⟨(Probes.shape _).2.1,(Probes.shape _).2.2.1⟩
  · rw [width]; omega
  rw [width]; omega

theorem menu {e r} (d K) (a : Probes.limit e ≤ d) (b : Probes.limit r ≤ d) :
    CarrierAmplification.menu (policy d K) e r :=
  fun _ h _ i g => False.elim (h (g.symm ▸ wide d a b i))

end F17.PredicateChoices
