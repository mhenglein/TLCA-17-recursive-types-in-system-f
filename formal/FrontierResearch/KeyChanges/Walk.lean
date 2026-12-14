import FrontierResearch.KeyChanges.Request

/-! Stop on the first change of some term price. No prior
repair can create that change on a backward step. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test interp rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open ChargedTests (Menu freeRates market)
variable {M : Menu forest Int} {σ : Env Node Int}

open MarkerChanges (many out consFits tracked quiet totalBill)
variable {u' v' : Node} {start : Bag Node}

open MarkerChanges (aligned matched backToInput supplied sums channel)


def equal (t : Ty) (k l : Bag Node) := ∀ h, total h t k = total h t l

theorem different (m : many (Change 1 3) p k l) (n : ¬ equal t k l) :
    ∃ a b w p' r d u v f, k = single u+f ∧ l = single v+f ∧
      Change 1 3 d a b ∧ End a b w p' blank t u v r := by
  obtain ⟨x,y,w,q,rfl,rfl⟩ := m
  obtain ⟨h,g⟩ := Classical.not_forall.mp n
  rw [total,weightSum,weightSum,weightOne,weightOne] at g
  obtain ⟨_,_,_,_,_,_,c,e⟩ := readEnd q (h:=h) (α:=blank) (t:=t) (fun a => g (by rw [fee,a]))
  exact ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,c,e⟩

theorem uncharged (m : many (Change 1 3) p k l) (n : ¬ equal t k l) (i) :
    supply (test free t) k i ↔ supply (test free t) l i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_,e⟩ := different m n
  exact MarkerChanges.factor _ (unchanged e) _ _

structure Crossing (s t : Ty) (e d : Tm) (u u' v : Node) (k l : Bag Node) : Prop where
  prior : fits (ancestor t v) k
  decode : table forest d u k
  fund : out e u' l
  edit : many (Change 1 3) true k l
  different : ¬ equal t k l
  old : strict t k
  new : strict t l
  bills : ∀ g π ρ, totalBill g t ρ k = amount g s π u ∧ totalBill g t ρ l = amount g s π u'

theorem later (a : Embeds 0 s t e d) (b : Request s u u' x y)
    {k l : Bag Node} (c : fits (ancestor t v) k) (r : table forest d u k)
    (w : many (Change 1 3) true k l) (f : out e u' l) (o : ∀ h, total h t k = fee h s u) :
    ∃ m n, Crossing s t e d u u' v m n := by
  by_cases z : equal t k l
  · have old (h) := (z h).symm.trans (o h)
    have n := next c w z
    rcases (channel (by decide : 1 ≠ 3) d).right r w with ⟨v,h,q⟩|⟨m,h,q⟩
    · have eq := ExactResources.singleEq (backToInput a q f)
      subst v
      have l : total (unit y) t l = fee (unit y) s u' := by
        rw [totalEq,feeEq];exact matched a q f b.new _ _ _
      exact False.elim (movement b (l.symm.trans (old _)))
    have hm : equal t l m := by
      apply Classical.byContradiction;intro e
      obtain ⟨_,_,g⟩ := aligned a b.old b.new q f (fun i => (uncharged h e i).symm)
      have l : total (unit y) t l = fee (unit y) s u' := by
        rw [totalEq,feeEq];exact (g _ _ _).2
      exact movement b (l.symm.trans (old _))
    rcases (supplied (sums _) (channel (by decide : 1 ≠ 3) e)).left f h with ⟨z,j,_⟩|⟨z,j₁,d'⟩
    · exact False.elim (noMore b j)
    exact later a b (next n h hm) q j₁ d' (fun g => (hm g).symm.trans (old g))
  obtain ⟨p,n,g⟩ := aligned a b.old b.new r f (uncharged w z)
  exact ⟨k,l,c,r,f,w,z,p,n,g⟩
termination_by MarkerChanges.mass (count 1) k
decreasing_by
  have h₀ : MarkerChanges.Drops (Change 1 3) (count 1) :=
    ⟨fun q => by rw [MarkerChanges.consumes (by decide) q];omega⟩
  exact Nat.lt_trans ((MarkerChanges.manyDrops h₀).less h) ((MarkerChanges.manyDrops h₀).less w)

theorem walk (a : Embeds 0 s t e d) (b : Request s u u' x y) (r : trace forest e d u v) :
    ∃ m n, Crossing s t e d u u' v m n := by
  obtain ⟨l,g,z,h⟩ := MarkerChanges.both r
  obtain ⟨c,o⟩ := built a b r z g
  rcases (supplied (sums _) (channel (by decide : 1 ≠ 3) e)).right h
    (MarkerChanges.one.mpr b.move) with ⟨l,q,z⟩|⟨l,q,_⟩
  · exact later a b c g q z o
  exact False.elim (noMore b q)

end F17.KeyChanges
