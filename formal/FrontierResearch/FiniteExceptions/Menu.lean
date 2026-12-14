import FrontierResearch.FiniteExceptions.Body

/-! The third label permits any chosen subset, with a
permanent substitute for each choice and top for coverage. -/
namespace F17.FiniteExceptions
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

open EmptyPath (signal copy top)

abbrev Offers := Nat → Prop
def whole : Offers := fun _ => True
def omitOne (i : Nat) : Offers := fun j => j ≠ i
def initial (i : Nat) : Offers := fun j => j < i
def contains (i : Nat) (s : Offers) := ∀ j, j < i → s j

def bottom : Mark := marked (fun _ => False)

def available (s : Offers) : Nat → Mark → Prop
  | 0,P => P = base
  | 1,P => ∃ i, P = signal i false
  | 2,P => P = top ∨ P = bottom ∨ (∃ i, P = copy i false) ∨ ∃ i, s i ∧ P = signal i false
  | _+3,_ => False

def menu (p : Offers) : Policy forest where
  permits L P := persistent P ∧ (L = nothing _ ∨ ∃ i, L = label i ∧ available p i P)
  all _ h := ⟨h,.inl rfl⟩
  legal h := h.1

theorem chosen {p i P} (x : persistent P) (o : available p i P) :
    (menu p).permits (label i) P := ⟨x,.inr ⟨i,rfl,o⟩⟩

theorem seen {p L P} (i) (h : (menu p).permits L P)
    (v : fits L (single i)) : available p i P := by
  have z := (fitsOne _ _).mp v
  rcases h.2 with rfl|⟨j,rfl,u⟩
  · exact False.elim z
  exact (show i = j from z).symm ▸ u

theorem readAt (p : Offers) (f) (i u) :
    allT (menu p) f none (need i u) ↔
    ∀ X, persistent X → available p i X → f X none u := by
  rw [allT,need,require,forest.ty.right,forest.ty.left]
  exact ⟨fun h X a e => h _ _ (chosen a e) (atLabel i),
    fun h _ _ a e => h _ ((menu p).legal a) (seen i a e)⟩

theorem extend (s) : extendsBy (menu s) (menu whole) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact (menu _).all _ a
  apply chosen a
  match i with
  | 0 | 1 | _+3 => exact h
  | 2 =>
    simp only [available] at h ⊢
    rcases h with e|e|e|⟨b,_,rfl⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    exact .inr (.inr (.inr ⟨b,trivial,rfl⟩))

theorem protectedChoice {L P} (o : (menu whole).permits L P) :
    ∃ n, ∀ s, contains n s → (menu s).permits L P := by
  rcases o with ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨0,fun _ _ => (menu _).all _ a⟩
  match i with
  | 0 | 1 | _+3 => exact ⟨0,fun _ _ => chosen a h⟩
  | 2 =>
    simp only [available] at h
    rcases h with e|e|e|⟨b,_,rfl⟩
    · exact ⟨0,fun _ _ => chosen a (.inl e)⟩
    · exact ⟨0,fun _ _ => chosen a (.inr (.inl e))⟩
    · exact ⟨0,fun _ _ => chosen a (.inr (.inr (.inl e)))⟩
    exact ⟨b+1,fun _ v => chosen a (.inr (.inr (.inr ⟨b,v b (by omega),rfl⟩)))⟩

theorem cup (p q) : covers (menu p) (menu q) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(menu _).all _ a,fun _ _ e => e⟩
  match i with
  | 0 | 1 | _+3 => exact ⟨P,chosen a h,fun _ _ e => e⟩
  | 2 => exact ⟨top,chosen (fun _ _ _ => trivial) (.inl rfl),fun _ _ _ => trivial⟩

theorem reflectsMenu (p q) : reflects (menu p) (menu q) := by
  rintro L P ⟨a,rfl|⟨i,rfl,h⟩⟩
  · exact ⟨P,(menu _).all _ a,fun _ => rfl⟩
  match i with
  | 0 | 1 | _+3 => exact ⟨P,chosen a h,fun _ => rfl⟩
  | 2 =>
    simp only [available] at h
    rcases h with e|e|e|⟨b,_,rfl⟩
    · exact ⟨P,chosen a (.inl e),fun _ => rfl⟩
    · exact ⟨P,chosen a (.inr (.inl e)),fun _ => rfl⟩
    · exact ⟨P,chosen a (.inr (.inr (.inl e))),fun _ => rfl⟩
    exact ⟨copy b false,chosen (substituteOK (markedY _)) (.inr (.inr (.inl ⟨b,rfl⟩))),fun _ => rfl⟩

theorem tips (p q t σ j z) :
    interp (menu p) t σ (some j) z ↔ interp (menu q) t σ (some j) z :=
  atTip (reflectsMenu p q) (reflectsMenu _ _) t _ (fun _ => rfl) z

end F17.FiniteExceptions
