import FrontierResearch.MarkerChanges.Invariant

/-! At the first type-visible change the old bag still
decodes, and the new one is funded by exactly one new input. -/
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

def out (e : Tm) (u : Node) (k : Bag Node) := supply (table forest e) k (single u)

inductive Earlier (i j : Nat) (t : Ty) (e d : Tm) (u u' : Node) (start : Bag Node) :
    Bag Node → Prop where
  | begin : Earlier i j t e d u u' start start
  | more {k l r : _} : Earlier i j t e d u u' start k →
      table forest d u k → many (Change i j) true k l → ¬ Vis i j t true k l →
      out e u' l → many (Change i j) false l r → ¬ Vis i j t false l r →
      Earlier i j t e d u u' start r

structure Crossing (i j : Nat) (s t : Ty) (e d : Tm) (u u' : Node) (start k l : Bag Node) :
    Prop where
  prior : Earlier i j t e d u u' start k
  decode : table forest d u k
  fund : out e u' l
  visible : Vis i j t true k l
  old : strict t k
  new : strict t l
  bills : ∀ g π ρ, totalBill g t ρ k = amount g s π u ∧ totalBill g t ρ l = amount g s π u'

structure Input (i j : Nat) (s : Ty) (u u' : Node) : Prop where
  fresh : i ≠ j
  gone : count i u' = 0
  location : Visible i j true s u u'
  old : rigid forest s u
  new : rigid forest s u'

theorem noMore (b : Input i j s u u') {w} (h : many (Change i j) p (single u') w) :
    False := by
  obtain ⟨_,q,_⟩ := alone h
  have a := consumes b.fresh q
  rw [b.gone] at a
  contradiction

theorem later (a : Embeds 0 s t e d) (b : Input i j s u u')
    {k l : Bag Node} (c : Earlier i j t e d u u' start k) (r : table forest d u k)
    (x : many (Change i j) true k l) (y : out e u' l) (o : score j t k = grade j s u) :
    ∃ m n, Crossing i j s t e d u u' start m n := by
  by_cases w : Vis i j t true k l
  · obtain ⟨h,h',g⟩ := aligned a b.old b.new r y (uncharged w)
    exact ⟨k,l,c,r,y,w,h,h',g⟩
  have old : score j t l = grade j s u :=
    Eq.trans (Classical.byContradiction fun e => w (bagVisible x (Ne.symm e))) o
  have raised : grade j s u' = grade j s u + 1 := pays b.fresh b.location
  rcases (channel b.fresh d).right r x with ⟨v,h,q⟩|⟨m,h,q⟩
  · have eq := ExactResources.singleEq (backToInput a q y)
    subst v
    have v : score j t l = grade j s u' :=
      matched a q y b.new (charge j) (standard _ _) (standard _ _)
    omega
  have hm : ¬ Vis i j t false l m := by
    intro v
    obtain ⟨_,_,g⟩ := aligned a b.old b.new q y (fun i => (uncharged v i).symm)
    have : score j t l = grade j s u' := (g (charge j) (standard _ _) (standard _ _)).2
    omega
  have o' : score j t m = grade j s u :=
    Eq.trans (Classical.byContradiction fun e => hm (bagVisible h (Ne.symm e))) old
  rcases (supplied (sums _) (channel b.fresh e)).left y h with ⟨z,j,_⟩|⟨z,j₁,d'⟩
  · exact False.elim (noMore b j)
  exact later a b (.more c r x w y h hm) q j₁ d' o'
termination_by mass (count i) k
decreasing_by
  have h₀ : Drops (Change i j) (count i) :=
    ⟨fun q => by rw [consumes b.fresh q];omega⟩
  exact Nat.lt_trans ((manyDrops h₀).less h) ((manyDrops h₀).less x)

theorem walk (a : Embeds 0 s t e d) (b : Input i j s u u')
    (r : table forest d u start) (c : out e u start) :
    ∃ k l, Crossing i j s t e d u u' start k l := by
  have h := one.mpr (rawChange b.location)
  rcases (supplied (sums _) (channel b.fresh e)).right c h with ⟨l,q,z⟩|⟨l,q,_⟩
  · exact later a b .begin r q z
      (matched a r c b.old (charge j) (standard _ _) (standard _ _))
  exact False.elim (noMore b q)

theorem startAt (a : Embeds 0 s t e d) (b : Input i j s u u')
    (r : trace forest e d u v) :
    ∃ k l m, supply (table forest e) k 0 ∧ table forest d u (single v+k) ∧
      Crossing i j s t e d u u' (single v+k) l m := by
  obtain ⟨k,r,c,h⟩ := both r
  obtain ⟨l,m,z⟩ := walk a b r h
  exact ⟨k,l,m,c,r,z⟩

end F17.MarkerChanges
