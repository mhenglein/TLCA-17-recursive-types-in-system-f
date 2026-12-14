import FrontierResearch.FamilyPrices.Names

/-! One finite list for all partner tokens with bounded sharing. Retain the set of domain behaviors, omitting all unpriced multiplicities. -/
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
open scoped ChargedTests
variable {W : Web}

variable {k : Nat}

def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | a::l => subsets l ++ (subsets l).map (fun w => a::w)

theorem chooseSet {A : Type} (l : List A) (P : A → Prop) :
    ∃ s ∈ subsets l, ∀ x, x ∈ s ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => exact ⟨[],List.mem_cons_self,by simp⟩
  | cons x l ih =>
    obtain ⟨s,j,h⟩ := ih
    by_cases a : P x
    · refine ⟨x::s,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨s,j,rfl⟩)),?_⟩
      intro y
      by_cases z : y = x
      · simp [z,a]
      simp [z,h]
    refine ⟨s,List.mem_append.mpr (.inl j),?_⟩
    intro y
    by_cases z : y = x
    · simp [z,h,a]
    simp [z,h]

def keys (k : Nat) : List (Key k) :=
  .inl true :: .inl false :: (List.finRange k).map Sum.inr

theorem inKeys (i : Key k) : i ∈ keys k := by
  cases i with
  | inl b => cases b <;> simp [keys]
  | inr j => simp [keys]

abbrev Curve (V : Web) (k : Nat) := (Nat → Dict V k) → Pay V
def param (V : Web) (k j : Nat) (i : Key k) : Curve V k := fun d => d j i

def arrow (V : Web) (k : Nat) (l : List (Curve V k)) (f : Curve V k) : Curve V k :=
  fun d a r => ∀ u, supply (fun p i => ∀ g ∈ l, g d p i) (V.tm.arg a) u →
                      f d (V.tm.result a) (r+u)

def privateRate (V : Web) (k : Nat) : Dict V k
  | .inl b => fun _ r => r = if b then 1 else 0
  | .inr _ => fun _ _ => False

def charge (V : Web) (k : Nat) (active : Bool) (f g : Curve V k) : Curve V k :=
  fun d a r => f (front (privateRate V k) d) (V.ty.result a) r ∧
    (V.ty.arg a = 0 → active = true →
      ∀ q, g (front (extremes V k q) d) (V.ty.result a) r)

def book (V : Web) (k : Nat) : Ty → List (Curve V k)
  | .var j => (keys k).map (param V k j)
  | .arr u t => (subsets (book V k u)).flatMap fun l => (book V k t).map (arrow V k l)
  | .all t => [false,true].flatMap fun b => (book V k t).flatMap fun f =>
      (book V k t).map (charge V k b f)

def paint (V : Web) (W : Web) (φ : W.D → Bool) : Tariff V W :=
  fun _ y => if φ y then 1 else 0

def represents (V W : Web) (φ : W.D → Bool) (n : Nat → W.D → Key k)
    (t : Ty) (b : W.D) (f : Curve V k) :=
  ∀ d, f d = read (paint V W φ) t (use d n) b

theorem group (V W : Web) (φ : W.D → Bool) (n : Nat → W.D → Key k)
    (t : Ty) (l : Bag W.D)
    (h : ∀ z, member z l → ∃ f ∈ book V k t, represents V W φ n t z f) :
    ∃ s ∈ subsets (book V k t), ∀ d,
      (fun p i => ∀ g ∈ s, g d p i) =
        allIn W l (read (paint V W φ) t (use d n)) := by
  obtain ⟨s,j,a⟩ := chooseSet (book V k t)
    (fun f => ∃ z, member z l ∧ represents V W φ n t z f)
  refine ⟨s,j,?_⟩
  intro d
  funext p i
  apply propext
  constructor
  · intro u x v
    obtain ⟨f,y,r⟩ := h x v
    rw [← r d]
    exact u f ((a f).mpr ⟨y,x,v,r⟩)
  intro u g e
  obtain ⟨z,v,r⟩ := ((a g).mp e).2
  rw [r d]
  exact u z v

end F17.FamilyPrices
