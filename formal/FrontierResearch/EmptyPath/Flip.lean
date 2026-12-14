import FrontierResearch.EmptyPath.Options

/-! Swap two tips. Relabeling acts on the entire space of
assignments, including every unrestricted choice. -/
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


def sw (i j : Nat) (c : Bool) := if j = i then !c else c
def changeBit (i : Nat) (t : Tip) : Tip := (t.1,sw i t.1 t.2)
def flip (i) (u : World) := u.map (changeBit i)
def alter (i : Nat) (p : Offer) : Offer := fun j c => p j (sw i j c)
def pull (i : Nat) (P : Mark) : Mark := fun u => P (flip i u)

@[simp] theorem swTwice (i j c) : sw i j (sw i j c) = c := by
  by_cases a : j = i <;> simp [sw,a]
@[simp] theorem bitTwice (i t) : changeBit i (changeBit i t) = t := by
  simp [changeBit]
@[simp] theorem twice (i u) : flip i (flip i u) = u := by
  cases u <;> simp [flip]
@[simp] theorem altTwice (i p) : alter i (alter i p) = p := by
  funext j c; simp [alter]
@[simp] theorem pullTwice (i P) : pull i (pull i P) = P := by
  funext u; simp [pull]
@[simp] theorem altBoth (i) : alter i both = both := rfl
@[simp] theorem altFixed (i) (b) : alter i (fixed i b) = fixed i (!b) := by
  funext j c
  by_cases a : j = i
  · cases b <;> cases c <;> simp [alter,fixed,sw,a]
  simp [alter,fixed,a]

theorem move {j k} (i) (v : reaches j k) : reaches (flip i j) (flip i k) := by
  rcases v with rfl|rfl
  · exact below _
  exact here _

theorem safe {P : Mark} (a : persistent P) (i) : persistent (pull i P) :=
  fun v => a (move i v)

theorem turnEq (i j k) : changeBit i j = k ↔ j = changeBit i k :=
  ⟨fun e => by rw [← e,bitTwice],fun e => by rw [e,bitTwice]⟩

@[simp] theorem pullBase (i) : pull i base = base := by
  funext u z; cases u <;> rfl

theorem pullKey (i k) : pull i (key k) = key (changeBit i k) := by
  funext u z; cases u <;> simp [pull,flip,key,turnEq]

theorem pullSignal (i j c) : pull i (signal j c) = signal j (sw i j c) := by
  funext u z
  cases u with
  | none => rfl
  | some t =>
    change (z = d → changeBit i t = (j,c)) = (z = d → t = (j,sw i j c))
    rw [turnEq];rfl

theorem pullCopy (i j c) : pull i (copy j c) = copy j (sw i j c) := by
  unfold copy
  rw [← pullSignal]
  funext u z; cases u <;> rfl

theorem turn {L P p} (i) (a : (mode p).permits L P) :
    (mode (alter i p)).permits L (pull i P) := by
  rcases a with ⟨a,rfl|⟨j,rfl,h⟩⟩
  · exact (mode _).all _ (safe a _)
  apply chosen (safe a _)
  match j with
  | 0 => rw [show P = base from h,pullBase]; rfl
  | 1 | 2 => exact False.elim h
  | 3 =>
    obtain ⟨k,rfl⟩ := h
    exact ⟨_,pullKey i k⟩
  | j+4 =>
    simp only [pick] at h ⊢
    rcases h with rfl|⟨c,rfl⟩|⟨c,u,rfl⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨_,pullCopy i j c⟩)
    exact .inr (.inr ⟨sw i j c,by simpa [alter] using u,pullSignal i j c⟩)


def rotated (i) (σ : Assignment forest) := fun j => pull i (σ j)

theorem rotation (i p t) (σ : Assignment forest) (u z) :
    interp (mode (alter i p)) t (rotated i σ) u z ↔
    interp (mode p) t σ (flip i u) z := by
  induction t generalizing σ u z with
  | var _ => rfl
  | arr _ _ ih jh =>
    rw [interp,interp]
    constructor
    · intro h j a b
      have e := move i a
      rw [twice] at e
      have t := fitsIff (ih σ (flip i j)) (forest.tm.arg z)
      rw [twice] at t
      have k := (jh σ _ _).mp (h _ e (t.mpr b))
      rwa [twice] at k
    intro h j a b
    exact (jh σ j _).mpr (h _ (move i a) ((fitsIff (ih σ j) _).mp b))
  | all _ ih =>
    have push (P) : rotated i (front P σ) = front (pull i P) (rotated i σ) := by
      funext j;cases j <;> rfl
    constructor
    · intro h L P a b
      apply (ih (front P σ) _ _).mp
      rw [push]
      exact h _ _ (turn _ a) b
    intro h L P a b
    have k := turn i a
    rw [altTwice] at k
    have e := (ih _ u _).mpr (h _ _ k b)
    rwa [push,pullTwice] at e

theorem turnLayer (i p U u z) :
    layer (mode (alter i p)) (pull i U) u z ↔ layer (mode p) U (flip i u) z := by
  have h := rotation i p (T Y) (front U (init forest)) u z
  rw [unfoldT,unfoldT] at h
  exact h

end F17.EmptyPath
