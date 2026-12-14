import FrontierResearch.MarkerChanges.Walk

/-! A zero-input token in a rigid bag has bill zero at
every tariff. A hidden change cannot move a label bill. -/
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

variable {start : Bag Node}

open ExactResources (fits fitsOne fitsEmpty fitsAt sumZero sumOne)
open ChargedTests (transfers other equalBill)
open ChildChoices (sumFits)

theorem consFits {P : Node → Prop} : fits P (single v+k) ↔ P v ∧ fits P k := by
  rw [sumFits,fitsOne]

theorem separate (h : strict t (single v + k))
    (a : test free t v 0) (b : supply (test free t) k 0) :
    rigid forest t v ∧ strict t k := by
  constructor
  · intro r
    exact ⟨fun w => (h _).mp ((addSupply _ _ _ _).mpr
      ⟨_,_,(oneSupply _ _ _).mpr w,b,addZero _⟩),fun e => e.symm ▸ a⟩
  intro r
  exact ⟨fun w => (h _).mp ((addSupply _ _ _ _).mpr
    ⟨_,_,(oneSupply _ _ _).mpr a,w,zeroAdd _⟩),fun e => e.symm ▸ b⟩

def quiet (t : Ty) (v : Node) := rigid forest t v ∧ ∀ (g : Rates forest) π, amount g t π v = 0

theorem paidZero (a : Has 0 [] e (.arr s t)) (b : table forest e v 0)
    (h : rigid forest t v) : quiet t v :=
  ⟨h,fun g π => ((price h g π 0).mp
    (transfers a b (market g) ((zeroSupply _ _).mpr rfl))).symm⟩

theorem zeroBag (a : Has 0 [] e (.arr s t)) (b : supply (table forest e) k 0)
    (h : strict t k) : fits (quiet t) k := by
  obtain ⟨l,rfl⟩ := listRep k
  induction l with
  | nil => exact fitsEmpty _
  | cons v l ih =>
    rw [← consB,addSupply] at b
    obtain ⟨x,y,q,w,g⟩ := b
    obtain ⟨rfl,rfl⟩ := sumZero g
    rw [oneSupply] at q
    have z := transfers a q free ((zeroSupply _ _).mpr rfl)
    obtain ⟨u,r⟩ := separate h z (other a w free)
    rw [← consB,consFits]
    exact ⟨paidZero a q u,ih w r⟩

theorem supplies (a : Has 0 [] e (.arr s t)) (b : supply (table forest e) k 0)
    (h : strict t k) (g π) : totalBill g t π k = 0 :=
  ((ratesOf h _ _ _).mp (other a b (market g))).symm

theorem reverseRaw (h : Change i j p u v) : Change j i p v u := by
  induction h with
  | here => exact .here _ _
  | poly _ _ ih => exact .poly _ ih
  | left _ _ _ ih => exact .left _ _ ih
  | right _ _ ih => exact .right _ ih

theorem reverseVisible (h : Visible i j p t u v) : Visible j i p t v u := by
  induction h with
  | here => exact .here _ _ _
  | poly _ _ ih => exact .poly _ ih
  | left _ _ _ ih => exact .left _ _ ih
  | right _ _ ih => exact .right _ ih

inductive Hidden (i j : Nat) (t : Ty) (x : Node) : Node → Prop where
  | refl : Hidden i j t x x
  | next {a b p : _} : Hidden i j t x a → Change i j p a b →
      ¬ Visible i j p t a b → Hidden i j t x b

def tracked (i j : Nat) (t : Ty) (v x : Node) :=
  grade j t x = 0 ∧ (grade i t x ≠ 0 → Hidden i j t v x)

theorem track {x y} (a : tracked i j t v x) (b : Change i j p x y)
    (h : ¬ Visible i j p t x y) : tracked i j t v y := by
  have h₁ : grade j t y = grade j t x :=
    Classical.byContradiction fun n => h (visible b (Ne.symm n))
  have h₂ : grade i t y = grade i t x :=
    Classical.byContradiction fun n => h (reverseVisible (visible (reverseRaw b) n))
  exact ⟨h₁.trans a.1,fun u => .next (a.2 (h₂ ▸ u)) b h⟩

theorem forward (a : fits (tracked i j t v) k) (b : many (Change i j) p k l)
    (h : ¬ Vis i j t p k l) : fits (tracked i j t v) l := by
  obtain ⟨x,y,w,g,rfl,rfl⟩ := b
  rw [consFits] at a ⊢
  exact ⟨track a.1 g (fun r => h ⟨_,_,_,r,rfl,rfl⟩),a.2⟩

theorem prior (a : fits (tracked i j t v) start)
    (b : Earlier i j t e d u u' start k) : fits (tracked i j t v) k := by
  induction b with
  | begin => exact a
  | more _ _ q h _ r g ih => exact forward (forward ih q h) r g

end F17.MarkerChanges
