import FrontierResearch.EmptyPath.Transfer

/-! A choice shared by two binders. A substitute keeps the
same tips and makes the root conclusion vacuous. -/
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

abbrev Offer := Nat → Bool → Prop
def both : Offer := fun _ _ => True
def fixed (i : Nat) (b : Bool) : Offer := fun j c => j ≠ i ∨ c = b

def spot (i : Nat) (b : Bool) : Tip → Prop := fun t => t = (i,b)
def signal (i b) := marked (spot i b)
def copy (i b) := substitute (signal i b)
def top : Mark := fun _ _ => True

def pick (p : Offer) : Nat → Mark → Prop
  | 0,P => P = base
  | 1,_ | 2,_ => False
  | 3,P => ∃ i, P = key i
  | i+4,P => P = top ∨ (∃ b, P = copy i b) ∨ ∃ b, p i b ∧ P = signal i b

def mode (p : Offer) : Policy forest where
  permits L P := persistent P ∧ (L = nothing _ ∨ ∃ i, L = label i ∧ pick p i P)
  all _ h := ⟨h,.inl rfl⟩
  legal h := h.1

theorem chosen {p i P} (x : persistent P) (o : pick p i P) :
    (mode p).permits (label i) P := ⟨x,.inr ⟨i,rfl,o⟩⟩

theorem seen {p L P} (i) (h : (mode p).permits L P)
    (v : fits L (single i)) : pick p i P := by
  have z := (fitsOne _ _).mp v
  rcases h.2 with rfl|⟨j,rfl,u⟩
  · exact False.elim z
  exact (show i = j from z).symm ▸ u

theorem readAt (p : Offer) (f) (i u) :
    allT (mode p) f none (need i u) ↔
    ∀ X, persistent X → pick p i X → f X none u := by
  rw [allT,need,require,forest.ty.right,forest.ty.left]
  exact ⟨fun h X a e => h _ _ (chosen a e) (atLabel i),
    fun h _ _ a e => h _ ((mode p).legal a) (seen i a e)⟩

theorem onMode (p) : enabled (mode p) :=
  ⟨_,_,chosen (i := 3) (keyOK (0,false)) ⟨_,rfl⟩,rfl⟩

theorem moreOptions (p) : extendsBy (mode p) (mode both) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact (mode both).all _ a
  apply chosen a
  match i with
  | 0 | 1 | 2 | 3 => exact h
  | i+4 =>
    simp only [pick] at h ⊢
    rcases h with e|e|⟨b,_,rfl⟩
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr ⟨b,trivial,rfl⟩)

theorem cup (p q) : covers (mode p) (mode q) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(mode p).all _ a,fun _ _ e => e⟩
  match i with
  | 0 | 1 | 2 | 3 => exact ⟨P,chosen a h,fun _ _ e => e⟩
  | i+4 => exact ⟨top,chosen (fun _ _ _ => trivial) (.inl rfl),fun _ _ _ => trivial⟩

theorem reflectMode (p q) : reflects (mode p) (mode q) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(mode p).all _ a,fun _ => rfl⟩
  match i with
  | 0 | 1 | 2 | 3 => exact ⟨P,chosen a h,fun _ => rfl⟩
  | i+4 =>
    simp only [pick] at h
    rcases h with e|e|⟨b,_,rfl⟩
    · exact ⟨P,chosen a (.inl e),fun _ => rfl⟩
    · exact ⟨P,chosen a (.inr (.inl e)),fun _ => rfl⟩
    exact ⟨copy i b,chosen (substituteOK (markedY _)) (.inr (.inl ⟨b,rfl⟩)),fun _ => rfl⟩

theorem joins (i) :
    Combines (mode (fixed i false)) (mode (fixed i true)) (mode both) := by
  refine ⟨moreOptions _,moreOptions _,?_,cup _ _,cup _ _⟩
  rintro L P ⟨a,rfl|⟨j,rfl,h⟩⟩
  · exact .inl ((mode _).all _ a)
  match j with
  | 0 | 1 | 2 | 3 => exact .inl (chosen a h)
  | j+4 =>
    simp only [pick] at h
    rcases h with e|e|⟨b,_,rfl⟩
    · exact .inl (chosen a (.inl e))
    · exact .inl (chosen a (.inr (.inl e)))
    cases b
    · exact .inl (chosen a (.inr (.inr ⟨_,.inr rfl,rfl⟩)))
    exact .inr (chosen a (.inr (.inr ⟨_,.inr rfl,rfl⟩)))

end F17.EmptyPath
