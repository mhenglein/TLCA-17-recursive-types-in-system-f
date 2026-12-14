import FrontierResearch.FamilyPrices.Typing

/-! A mixed choice of decoder arguments is covered at the required price, including when the auxiliary argument is in an unpriced coordinate. -/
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

variable {n : Nat} {s t : Ty} {e d : Tm}

theorem entry (h : Has n [] e (.arr s t)) (m : Menu V w R) (σ)
    {a l r} {b : Terms w} {k : ∀ i, Bag (w i).D}
    (g : table V e a l) (u : ∀ i, table (w i) e (b i) (k i))
    (z : supply (across (test m s σ) k) l r) : test m t σ a b r := by
  have f := typed (m := m) (S := fun i => Bag (w i).D)
    (σ := σ) (ξ := empty _ _) (ρ := empty _ _)
    (η := fun _ => empty _ _) (ψ := fun _ => empty _ _) h
    (by intro j; simp only [empty,FamilyTraces.missing]; exact m.all _) (by intro i j o; simp at o)
    _ _ (ChargedTests.atZero g) (fun i => (w i).tm.code (k i) (b i)) fun i => ⟨0,u i⟩
  simp only [test,Slot.left,Slot.right,zeroAdd] at f
  exact f r z

theorem compare (u : Has n [] e (.arr s t)) (v : Has n [] d (.arr t s))
    {a b} {p q : Terms w} (g : trace V e d a b)
    (h : ∀ i, trace (w i) e d (p i) (q i)) (m : Menu V w R) (σ r) :
    test m s σ a p r ↔ test m t σ b q r := by
  classical
  constructor
  · intro y
    exact entry u m σ g.1 (fun i => (h i).1)
      ((oneSupply _ _ _).mpr ((acrossOne _ _ _ _).mpr y))
  intro y
  obtain ⟨k,dk,ek⟩ := g.2
  obtain ⟨l,c⟩ := Classical.skolem.mp fun i => (h i).2
  let K i := single (q i) + l i
  apply entry v m σ (k := K) dk (fun i => (c i).1)
  have avail (x : Terms w) (hx : ∀ i, member (x i) (K i)) :
      ∃ ls : ∀ i, Bag (w i).D, (∀ i, table (w i) e (x i) (ls i)) ∧
        (x ≠ q → ∃ i, ls i = 0) := by
    refine ⟨fun i => if x i = q i then single (p i) else 0,?_,?_⟩
    · intro i
      dsimp only
      split
      · rename_i eq
        rw [eq]
        exact (h i).1
      · rename_i ne
        exact (listed (h i).1 (c i).2 (hx i)).resolve_left fun t => ne t.1
    · intro ne
      obtain ⟨j,bad⟩ := Classical.not_forall.mp (fun z => ne (funext z))
      exact ⟨j,if_neg bad⟩
  refine (addSupply _ _ _ _).mpr ⟨r,0,(oneSupply _ _ _).mpr ?_,?_,addZero _⟩
  · intro x hx
    by_cases eq : x = q
    · exact eq.symm ▸ y
    obtain ⟨ls,a1,a2⟩ := avail x hx
    obtain ⟨j,bad⟩ := a2 eq
    exact entry u m σ g.1 a1 ((oneSupply _ _ _).mpr (atEmpty j bad))
  · apply ChargedTests.widen
      (x := offer R (fun z => across (test m t σ) K z 0))
    · rintro z _ ⟨g,rfl⟩; exact g
    apply provided
    refine ExactResources.suppliesZero ?_ ek
    intro z i x hx
    obtain ⟨_,a1,_⟩ := avail x hx
    exact entry u m σ i a1 ((zeroSupply _ _).mpr rfl)

end F17.FamilyPrices
