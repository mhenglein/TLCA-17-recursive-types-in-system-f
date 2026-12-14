import FrontierResearch.PredicateChoices.Policy

namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (Can Assignment extendAt initial ap cp cb bot)
open Joins (identity ci)

variable {d i r : Nat} {A : Table} {z : Value} {t : Ty} {f p : D}

theorem shape : (U d i A).holds (record r z.1 (code t) f p) ↔
    ¬ (t = tag d r ∧ f = identity ∧ p = payloadAt r z.1) := by
  constructor
  · rintro k ⟨rfl,rfl,rfl⟩
    exact misses _ _ _ _ _ k
  intro h
  constructor
  · intro j a b y e; have := (equal e).1; omega
  intro j y e
  obtain ⟨u,v,w,l⟩ := equal e
  have g : r = j := by omega
  subst j
  have s : z = y := Subtype.ext v
  subst y
  exact h ⟨inject w,ExactStep.unpack l⟩

def reaches (W : Policy) d r A (z : Value) (σ : Assignment) :=
  ∃ q, W (tag d r) q ∧ subset q (U d (r+1) A) ∧
    holds W (B r) (extendAt 0 q σ) (payloadAt r z.1)

theorem unroll (W d r A) (z : Value) (σ) :
    holds W (B (r+1)) (extendAt 0 (U d (r+1) A) σ) (payloadAt (r+1) z.1) ↔
    ¬ reaches W d r A z (extendAt 0 (U d (r+1) A) σ) := by
  rw [B,payloadAt]
  constructor
  · rintro h ⟨q,u,s,k⟩
    have b := h _ (legal _ _) q u identity ci (by
      intro x v l
      rw [Joins.identity,Tags.eval Tags.Boundary.finId v]
      exact s x v l) _ (payloadGood _ z.2) k
    rw [run _ _ (show Closed (code (tag d r)) from cp _) ci (payloadGood _ z.2)] at b
    exact misses _ _ _ _ z b
  intro g t _ q a f v y p w l
  rw [run _ _ (show Closed (code t) from cp _) v w]
  apply (shape (z := z)).mpr
  rintro ⟨rfl,rfl,rfl⟩
  apply g
  refine ⟨q,a,?_,l⟩
  intro x b e
  have k := y x b e
  rw [Joins.identity,Tags.eval Tags.Boundary.finId b] at k
  exact k

/-- One assignment per new row. The agreement condition retains
every earlier choice, including the initial unrestricted tail. -/
def win (K : Matrix) (z : Value) : Nat → Table → Prop
  | 0, A => ∃ L, agree 1 A L ∧ K L z
  | m+1, A => ∃ L, agree (m+2) A L ∧ ¬ win K z m L

def demand (K : Matrix) (m : Nat) (z : Value) := ∀ A, win K z m A

end F17.PredicateChoices
