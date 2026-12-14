import FrontierResearch.FamilyPrices.Visits

/-! At an unrestricted universal, only values seen with both signs need arbitrary prices. The two other names have constant opposite meanings. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

abbrev Key (k : Nat) := Sum Bool (Fin k)
abbrev Dict (V : Web) (k : Nat) := Key k → Pay V
variable {k : Nat}

def lookup (d : Dict V k) (n : W.D → Key k) : Fee V W := fun a b r => d (n (b ())) a r

def extremes (V : Web) (k : Nat) (f : Fin k → Pay V) : Dict V k
  | .inl b => fun _ _ => b = true
  | .inr i => f i

def use (d : Nat → Dict V k) (n : Nat → W.D → Key k) : Nat → Fee V W :=
  fun j => lookup (d j) (n j)

theorem names {t : Ty} {b : W.D} (s : small W k t b) :
    ∃ n : W.D → Key k, ∀ (c : Tariff V W) (σ : Nat → Fee V W) a r,
      (∀ P, read c t (front P σ) b a r) ↔
      (∀ f, read c t (front (lookup (extremes V k f) n) σ) b a r) := by
  classical
  obtain ⟨f,h⟩ := s
  let n (x : W.D) : Key k :=
    if a : ∃ i, f i = x then .inr (Classical.choose a)
    else .inl (decide (sees W t b 0 x false))
  refine ⟨n,fun c σ a r => ⟨fun y g => y _,?_⟩⟩
  intro y P
  let g (i : Fin k) : Pay V := fun p u => P p (fun _ => f i) u
  apply mono _ _ _ _ _ _ _ _ _ (y g)
  · rintro (_|j) x e p u v
    · change extremes V k g (n x) p u at v
      have tr : sees W t b 0 x true := e
      unfold n at v
      split at v
      · rename_i hit
        change P p (fun _ => f (Classical.choose hit)) u at v
        rw [Classical.choose_spec hit] at v
        exact v
      · rename_i miss
        have z : sees W t b 0 x false := of_decide_eq_true v
        exact False.elim (miss (h x ⟨tr,z⟩))
    exact v
  · rintro (_|j) x e p u v
    · change extremes V k g (n x) p u
      unfold n
      split
      · rename_i hit
        change P p (fun _ => f (Classical.choose hit)) u
        rw [Classical.choose_spec hit]
        exact v
      exact decide_eq_true e
    exact v

theorem useFront (d : Nat → Dict V k) (n : Nat → W.D → Key k) (D : Dict V k) (N : W.D → Key k) :
    use (front D d) (front N n) = front (lookup D N) (use d n) := by
  funext i
  cases i <;> rfl

end F17.FamilyPrices
