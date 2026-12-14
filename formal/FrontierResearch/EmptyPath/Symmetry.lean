import FrontierResearch.EmptyPath.Flip

/-! A failed conclusion can be kept false when an assignment
is intersected with its image. With a label present we switch
a group away from the support of the offered predicate. -/
namespace F17.EmptyPath
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W)
open PairedTraces (nilLeft onSingles Down)

variable {t : Ty} {w : Web}


def symmAt (i : Nat) (P : Mark) : Mark := fun u z => P u z ∧ pull i P u z

theorem symmetric (i P) : pull i (symmAt i P) = symmAt i P := by
  funext u z
  simp only [pull,symmAt,twice,and_comm]

theorem safeMeet {P : Mark} (a : persistent P) (i) : persistent (symmAt i P) :=
  fun e z h => ⟨a e z h.1,safe a i e z h.2⟩

theorem away (j : Nat) : ∃ i : Nat, i < 2 ∧ j ≠ i := by
  by_cases a : j = 0
  · exact ⟨1,by decide,by omega⟩
  exact ⟨0,by decide,a⟩

theorem outside {P : Mark} {k} (a : pick both k P) :
    ∃ i, i < 2 ∧ pull i P = P ∧ pick (fixed i false) k P := by
  match k with
  | 0 =>
    rw [show P = base from a]
    exact ⟨0,by decide,pullBase _,rfl⟩
  | 1 | 2 => exact False.elim a
  | 3 =>
    obtain ⟨⟨j,c⟩,rfl⟩ := a
    obtain ⟨i,l,v⟩ := away j
    exact ⟨i,l,by rw [pullKey];simp [changeBit,sw,v],⟨_,rfl⟩⟩
  | j+4 =>
    obtain ⟨i,l,v⟩ := away j
    refine ⟨i,l,?_⟩
    simp only [pick] at a ⊢
    rcases a with rfl|⟨b,rfl⟩|⟨b,h,rfl⟩
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨by rw [pullCopy];simp [sw,v],.inr (.inl ⟨_,rfl⟩)⟩
    exact ⟨by rw [pullSignal];simp [sw,v],.inr (.inr ⟨b,.inl v,rfl⟩)⟩

theorem permitted {L P} (a : (mode both).permits L P) :
    ∃ i, i < 2 ∧ (mode (fixed i false)).permits L (symmAt i P) := by
  rcases a with ⟨a,rfl|⟨k,rfl,u⟩⟩
  · exact ⟨0,by decide,(mode _).all _ (safeMeet a _)⟩
  obtain ⟨i,h,b,e⟩ := outside u
  have s : symmAt i P = P := by
    funext j z
    simp [symmAt,b]
  exact ⟨i,h,by rw [s];exact chosen a e⟩

theorem fromFixed {i U} (a : pull i U = U) (j z) :
    layer (mode (fixed i false)) U j z → layer (mode both) U j z := by
  cases j with
  | none =>
    intro h
    have r := turnLayer i (fixed i false) U none z
    rw [altFixed,a] at r
    exact merge (joins i) _ _ _ h (r.mpr h)
  | some t => exact (laterSame (reflectMode _ _) (reflectMode _ _) U t z).mp

theorem forward (i U) :
    fromHere none (layer (mode (fixed i false)) (symmAt i U)) (layer (mode both) U) :=
  fun j e z h => monotone (mode both) (fun _ _ _ v => v.1) j e z
    (fromFixed (symmetric i U) j z h)

theorem swapped (i U) (j z) :
    layer (mode (fixed i false)) (symmAt i U) j z → layer (mode both) U (flip i j) z := by
  intro h
  have b := fromFixed (symmetric i U) _ _ h
  have k := turnLayer i both (symmAt i U) j z
  rw [altBoth,symmetric] at k
  exact monotone (mode both) (fun _ _ _ v => v.1) _ (below _) z (k.mp b)

theorem closes (i U z) :
    arr forest (layer (mode both) U) U none z →
    arr forest (layer (mode (fixed i false)) (symmAt i U)) (symmAt i U) none z := by
  intro h j a b
  exact ⟨h j a (included (forward i U j a) b),h _ (below _) (included (swapped i U j) b)⟩

def stable (t : Ty) := ∀ z,
  (∀ i, i < 2 → test (mode (fixed i false)) t none z) → test (mode both) t none z

theorem stableJ : stable Jty := by
  intro z h
  rw [unfoldJ]
  intro L U a d j _ u
  cases j with
  | none =>
    obtain ⟨i,l,m⟩ := permitted a
    have k := h i l
    rw [unfoldJ] at k
    exact (k _ _ m d _ (here _) (included (closes i U) u)).1
  | some k =>
    have e := atTip (reflectMode (fixed 0 false) both) (reflectMode _ _) Jty k
      (σ := init forest) (τ := init forest) (fun _ => rfl) z
    have b : test (mode both) Jty (some k) z :=
      e.mp (later _ _ (initOK _) (below _) _ (h 0 (by decide)))
    rw [unfoldJ] at b
    exact b _ _ a d _ (here _) u

end F17.EmptyPath
