import FrontierResearch.LocalCharges.Fresh

/-! Separate the two classes of labels. A mixed demand
does not fit any offered predicate. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}


abbrev offer (P : Nat → Prop) := ExactResources.offer Int P
abbrev plain := offer (fun i => i ≠ 3)
abbrev special := offer (fun i => i = 3)
abbrev zero := priced (fun _ : Node => 0)

def menu (h : Node → Int) : Menu forest Int where
  permits L P := L = noneV _ _ ∨ (L = plain ∧ P = zero) ∨ (L = special ∧ P = priced h)
  all _ := .inl rfl

theorem useOffer (P : Nat → Prop) (l : Bag Nat) (i) :
    supply (offer P) l i ↔ fits P l ∧ i = 0 := by
  obtain ⟨a,rfl⟩ := listRep l
  rw [ExactResources.fitsAt]
  induction a generalizing i with
  | nil =>
    rw [show bag ([] : List Nat) = 0 from rfl,zeroSupply]
    simp
  | cons x l u =>
    rw [← consB,addSupply,List.forall_mem_cons]
    constructor
    · rintro ⟨j,k,p,q,rfl⟩
      obtain ⟨a,rfl⟩ := (oneSupply _ _ _).mp p
      obtain ⟨b,rfl⟩ := (u k).mp q
      exact ⟨⟨a,b⟩,rfl⟩
    rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨0,0,(oneSupply _ _ _).mpr ⟨a,rfl⟩,(u _).mpr ⟨b,rfl⟩,rfl⟩

theorem conflict (a : clear w) (b : fits (fun i => i = 3) w) : w = 0 := by
  obtain ⟨r,rfl⟩ := listRep w
  cases r with
  | nil => rfl
  | cons x l =>
    unfold clear at a
    rw [ExactResources.fitsAt,List.forall_mem_cons] at a b
    exact False.elim (a.1 b.1)

theorem atEmpty (M : Menu forest Int) (q : forest.ty.arg x = 0) (i) :
    interp M (.all b) σ x i ↔ ∀ P, interp M b (front P σ) (forest.ty.result x) i := by
  simp only [interp]
  rw [q]
  constructor
  · intro u P
    simpa using u _ P (M.all _) 0 ((zeroSupply _ _).mpr rfl)
  intro y _ P _ j l
  rw [(zeroSupply _ _).mp l,Int.add_zero]
  exact y _

theorem atPlain (h : Node → Int) (q : clear (forest.ty.arg x)) (n : forest.ty.arg x ≠ 0) (i) :
    interp (menu h) (.all b) σ x i ↔
      interp (menu h) b (front zero σ) (forest.ty.result x) i := by
  constructor
  · intro u
    simpa using u _ _ (.inr (.inl ⟨rfl,rfl⟩)) 0 ((useOffer _ _ _).mpr ⟨q,rfl⟩)
  rintro y L P (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) j l
  · exact False.elim (ChargedTests.noEmpty _ n _ l)
  · rwa [((useOffer _ _ _).mp l).2,Int.add_zero]
  exact False.elim (n (conflict q ((useOffer _ _ _).mp l).1))

theorem atFree (n : forest.ty.arg x ≠ 0) (i) :
    interp free (.all b) σ x i ↔ interp free b (front zero σ) (forest.ty.result x) i := by
  rw [fixed _ _ _ _ _ n,freeRates,ChargedTests.labelZero,Int.add_zero];rfl

theorem atNew (h : Node → Int) (a : clear w) (i) :
    interp (menu h) (.all b) σ (forest.ty.code (single 3+w) z) i ↔
      (w = 0 → interp (menu h) b (front (priced h) σ) z i) := by
  simp only [interp]
  rw [forest.ty.left,forest.ty.right]
  constructor
  · rintro g rfl
    rw [ExactResources.Cost.addZero] at g
    simpa using g _ _ (.inr (.inr ⟨rfl,rfl⟩)) 0 ((oneSupply special 3 _).mpr ⟨rfl,rfl⟩)
  rintro y L P (rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩) j l
  · exact False.elim (ChargedTests.noEmpty _
      (fun r => ExactResources.singleNe _ (ExactResources.sumZero r).1) _ l)
  · exact False.elim ((MarkerChanges.fitLabel.mp ((useOffer _ _ _).mp l).1).1 rfl)
  obtain ⟨g,rfl⟩ := (useOffer _ _ _).mp l
  rw [Int.add_zero]
  exact y (conflict a (MarkerChanges.fitLabel.mp g).2)

end F17.LocalCharges
