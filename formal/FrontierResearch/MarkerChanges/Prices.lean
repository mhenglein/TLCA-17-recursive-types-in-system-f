import FrontierResearch.MarkerChanges.Decrease

/-! At a matched endpoint, the bill for the entire decoder
bag is determined, including entries paid at zero input. -/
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

theorem backToInput (a : Embeds 0 s t e d) (b : table forest d u l)
    (c : supply (table forest e) l k) : k = single u := by
  have h : ExactResources.step forest d (table forest e) u k :=
    ⟨_,0,k,b,c,zeroAdd _⟩
  rw [ExactResources.law forest a] at h
  exact h

variable {R : Type} [Cost R]

theorem funded (a : Has 0 [] e (.arr s t))
    (c : supply (table forest e) k (single u)) {m : ChargedTests.Menu forest R} {r}
    (h : test m s u r) : supply (test m t) k r := by
  obtain ⟨v,l,rfl,b,p⟩ := ExactResources.distinguish c
  have g := ChargedTests.transfers a b m ((oneSupply _ _ _).mpr h)
  exact (addSupply _ _ _ _).mpr ⟨r,0,(oneSupply _ _ _).mpr g,
    ChargedTests.other a p m,addZero _⟩

theorem samePrice (a : Embeds 0 s t e d) (b : table forest d u k)
    (c : supply (table forest e) k (single u)) (m : ChargedTests.Menu forest R) (r) :
    supply (test m t) k r ↔ test m s u r :=
  ⟨ChargedTests.transfers a.decode b m, funded a.code c⟩

noncomputable def totalBill (g : Rates forest) (t : Ty) (π : Plan forest t) :=
  weight (amount g t π)

theorem matched (a : Embeds 0 s t e d) (b : table forest d u k)
    (c : supply (table forest e) k (single u)) (h : rigid forest s u)
    (g : Rates forest) (π : Plan forest s) (ρ : Plan forest t) :
    totalBill g t ρ k = amount g s π u := by
  have z := (samePrice a b c _ _).mpr ((h 0).mpr rfl)
  have w := (ChargedTests.supplyMoves (ChargedTests.shiftTest g t ρ) _ _).mp z
  rw [Int.zero_add] at w
  exact (price h g π _).mp ((samePrice a b c _ _).mp w)

theorem both (h : trace forest e d u v) :
    ∃ k, table forest d u (single v + k) ∧ supply (table forest e) k 0 ∧
      supply (table forest e) (single v + k) (single u) := by
  obtain ⟨k,a,b⟩ := h.2
  exact ⟨k,a,b,(addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr h.1,b,addZero _⟩⟩

def charge (j : Nat) : Rates forest := ⟨fun n => if n = j then 1 else 0,fun _ => 0⟩
noncomputable def grade (j : Nat) (t : Ty) := amount (charge j) t (standard forest t)
noncomputable def score (j : Nat) (t : Ty) := weight (grade j t)

theorem gradeVar (j i z) : grade j (.var i) z = 0 := rfl
theorem gradeArrow (j a b z) :
    grade j (.arr a b) z = grade j b (forest.tm.result z) - score j a (forest.tm.arg z) := by
  rw [grade,amount,bill];rfl

theorem gradePoly (j b z) :
    grade j (.all b) z = grade j b (forest.ty.result z) -
      weight (charge j).label (forest.ty.arg z) := by
  have f : front (fun _ : Node => (0:Int)) (ChargedTests.zeros forest) =
      ChargedTests.zeros forest := by funext x;cases x <;> rfl
  rw [grade,amount,bill,standard]
  split
  · rename_i h
    rw [f,h,weightZero,Int.sub_zero];rfl
  rw [show (charge j).term = fun _ => 0 from rfl,f];rfl

end F17.MarkerChanges
