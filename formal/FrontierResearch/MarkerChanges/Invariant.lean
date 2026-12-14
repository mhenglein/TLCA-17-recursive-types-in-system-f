import FrontierResearch.MarkerChanges.Visible

/-! A visible edit preserves the entire zero-tariff test,
even at a nonrigid token and under arbitrary assignments. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

open TraceRelabeling (Ranked tm ty size)
variable {i j : Nat} {u v z : Node}

open ExactResources (weight weightOne weightZero weightSum)
open scoped ChargedTests
open ChargedTests (rigid price Rates Plan standard amount bill freeRates market test)
variable {s t : Ty} {e d : Tm} {u' v' : Node} {k l : Bag Node}

open ChargedTests (interp labelZero fixed unrestricted supplyMoves shiftTest transfers)
noncomputable abbrev free := market (freeRates forest)

theorem factor {R : Type} [Cost R] {A : Type} (x : Value A R)
    {u v : A} (h : ∀ r, x u r ↔ x v r) (k r) :
    supply x (single u+k) r ↔ supply x (single v+k) r := by
  simp only [addSupply,oneSupply,h]

theorem preserved (h : Visible i j p t u v) (σ r) :
    interp free t σ u r ↔ interp free t σ v r := by
  induction h generalizing σ r with
  | here b l z =>
    have nonzero (k : Nat) : single k + l ≠ 0 :=
      fun w => ExactResources.singleNe _ (ExactResources.sumZero w).1
    rw [fixed _ _ _ _ _ (by rw [forest.ty.left];exact nonzero _),
      fixed _ _ _ _ _ (by rw [forest.ty.left];exact nonzero _),
      forest.ty.right,forest.ty.right,freeRates,labelZero,labelZero]
  | poly l _ ih =>
    simp only [interp]
    rw [forest.ty.left,forest.ty.left,forest.ty.right,forest.ty.right]
    exact forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ =>
      forall_congr' fun _ => imp_congr_right fun _ => ih _ _
  | @left p u v a b l z _ ih =>
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact forall_congr' fun _ => imp_congr_left (factor _ (ih σ) _ _)
  | right k _ ih =>
    simp only [interp]
    rw [forest.tm.left,forest.tm.left,forest.tm.right,forest.tm.right]
    exact forall_congr' fun _ => imp_congr_right fun _ => ih _ _

def Vis (i j : Nat) (t : Ty) : Edit (Bag Node) :=
  many (fun p => Visible i j p t)

theorem uncharged (c : Vis i j t p k l) (r) :
    supply (test free t) k r ↔ supply (test free t) l r := by
  obtain ⟨x,y,r',q,rfl,rfl⟩ := c
  exact factor _ (preserved q _) _ _

def strict (t : Ty) (k : Bag Node) := ∀ r, supply (test free t) k r ↔ r = 0

theorem ratesOf (h : strict t k) (g : Rates forest) (π : Plan forest t) (r) :
    supply (test (market g) t) k r ↔ r = totalBill g t π k := by
  have q := supplyMoves (shiftTest g t π) k (r - totalBill g t π k)
  unfold totalBill at *
  rw [Int.sub_add_cancel,h] at q
  exact q.symm.trans (by omega)

theorem aligned (a : Embeds 0 s t e d)
    (h : rigid forest s u) (h' : rigid forest s u')
    (b : table forest d u k) (c : supply (table forest e) l (single u'))
    (w : ∀ r, supply (test free t) k r ↔ supply (test free t) l r) :
    strict t k ∧ strict t l ∧ ∀ g π ρ,
      totalBill g t ρ k = amount g s π u ∧ totalBill g t ρ l = amount g s π u' := by
  have g : strict t k := by
    intro r
    exact ⟨fun v => (h r).mp (transfers a.decode b _ v),
      fun v => (w r).mpr (funded a.code c ((h' r).mpr v))⟩
  have f : strict t l := fun r => (w r).symm.trans (g r)
  refine ⟨g,f,fun m π ρ => ⟨?_,?_⟩⟩
  · exact (price h m π _).mp (transfers a.decode b _ ((ratesOf g m ρ _).mpr rfl))
  exact ((ratesOf f m ρ _).mp (funded a.code c ((price h' m π _).mpr rfl))).symm

end F17.MarkerChanges
