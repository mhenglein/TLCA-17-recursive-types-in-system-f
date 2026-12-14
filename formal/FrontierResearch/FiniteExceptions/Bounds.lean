import FrontierResearch.FiniteExceptions.Missing

/-! Protect a finite initial segment. The conclusion is
uniform over a prefix of assignments that may still vary. -/
namespace F17.FiniteExceptions
open ChoiceUnions
open ExactResources (Web Bag single trace fits fitsOne fitsEmpty nothing listRep supply
  Value oneSupply zeroSupply addSupply consB weight weightOne weightZero weightSum)
open FiniteSpecialisation.Relative (T a)
open TraceRelabeling (forest Node leaf Jty Y require skip ask)
open MarkedObservations (member fitsMembers)
open SwappedModels (front)
open NestedChoices (F W sign signed Prefix)
open PairedTraces (nilLeft onSingles Down)

variable {t u : Ty} {n : Nat} {v : Bool} {z : Node} {σ : Assignment forest}
open EmptyPath (signal top copy)


def toSide (v : Bool) (p q : Prop) := if v then p → q else q → p

def near (n : Nat) (s : Offers) := ∃ i, n ≤ i ∧ s = omitOne i

theorem includedBefore {n s} (h : near n s) : contains n s := by
  obtain ⟨i,e,rfl⟩ := h
  intro j l
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le l e)

def bounded (n : Nat) (v : Bool) (t : Ty) (σ : Assignment forest) (z : Node) :=
  ∃ b, ∀ s, near b s → ∀ τ, Prefix σ n τ → ready τ →
    toSide v (interp (menu s) t τ none z) (interp (menu whole) t τ none z)

def safe (n : Nat) (v : Bool) (t : Ty) := ∀ σ z, bounded n v t σ z

theorem enlarge {b c s} (a : b ≤ c) (h : near c s) : near b s := by
  obtain ⟨i,l,rfl⟩ := h
  exact ⟨i,Nat.le_trans a l,rfl⟩

theorem common (l : Bag Node) (p : Node → Offers → Prop)
    (h : ∀ x, member x l → ∃ b, ∀ s, near b s → p x s) :
    ∃ b, ∀ s, near b s → ∀ x, member x l → p x s := by
  obtain ⟨k,rfl⟩ := listRep l
  have e (x) (l : List Node) : member x (ExactResources.bag l) ↔ x ∈ l := by
    constructor
    · intro a
      exact (fitsMembers _ _).mp ((ExactResources.fitsAt (fun u => u ∈ l) l).mpr
        (fun _ b => b)) _ a
    exact fun a => ⟨_,rfl,a⟩
  simp only [e] at h ⊢
  induction k with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨b,g⟩ := h a List.mem_cons_self
    obtain ⟨c,r⟩ := ih (fun x d => h x (List.mem_cons_of_mem _ d))
    refine ⟨max b c,fun s v x u => ?_⟩
    rcases List.mem_cons.mp u with rfl|k
    · exact g s (enlarge (Nat.le_max_left _ _) v)
    exact r s (enlarge (Nat.le_max_right _ _) v) _ k

theorem variableOK (n v i σ z) : bounded n v (.var i) σ z :=
  ⟨0,fun _ _ _ _ _ => by cases v <;> exact id⟩

theorem arrowOK
    (l : ∀ x, member x (forest.tm.arg z) → bounded n (!v) u σ x)
    (r : bounded n v t σ (forest.tm.result z)) : bounded n v (.arr u t) σ z := by
  obtain ⟨b,m⟩ := common _ (fun x s => ∀ τ, Prefix σ n τ → ready τ →
      toSide (!v) (interp (menu s) u τ none x) (interp (menu whole) u τ none x)) l
  obtain ⟨c,k⟩ := r
  refine ⟨max b c,fun s h τ a o => ?_⟩
  have f (x) (d : member x (forest.tm.arg z)) :=
    m s (enlarge (Nat.le_max_left _ _) h) x d τ a o
  have g := k s (enlarge (Nat.le_max_right _ _) h) τ a o
  cases v
  · change interp (menu whole) (.arr u t) τ none z → interp (menu s) (.arr u t) τ none z
    intro p j e l
    cases j with
    | none => exact g (p _ e ((fitsMembers _ _).mpr fun x d => f x d ((fitsMembers _ _).mp l x d)))
    | some j => exact (tips _ _ _ _ j _).mp (p _ e (included (fun x => (tips _ _ u τ j x).mp) l))
  change interp (menu s) (.arr u t) τ none z → interp (menu whole) (.arr u t) τ none z
  intro p j e l
  cases j with
  | none => exact g (p _ e ((fitsMembers _ _).mpr fun x d => f x d ((fitsMembers _ _).mp l x d)))
  | some j => exact (tips _ _ _ _ j _).mp (p _ e (included (fun x => (tips _ _ u τ j x).mp) l))

theorem negative (h : bounded (n+1) false t σ (forest.ty.result z)) :
    bounded n false (.all t) σ z := by
  obtain ⟨b,v⟩ := h
  refine ⟨b,fun s d τ a l => ?_⟩
  change interp (menu whole) (.all t) τ none z → interp (menu s) (.all t) τ none z
  intro g L P o f
  exact v s d _ (.more P a) (more l o.1) (g L P (extend s L P o) f)

theorem positive (h : ∀ P, bounded 0 true t (front P σ) (forest.ty.result z)) :
    bounded 0 true (.all t) σ z := by
  by_cases g : interp (menu whole) (.all t) σ none z
  · refine ⟨0,fun _ _ _ k _ => ?_⟩
    cases k
    exact fun _ => g
  unfold interp at g
  obtain ⟨L,b⟩ := Classical.not_forall.mp g
  obtain ⟨P,a⟩ := Classical.not_forall.mp b
  obtain ⟨o,r⟩ := Classical.not_imp.mp a
  obtain ⟨f,w⟩ := Classical.not_imp.mp r
  obtain ⟨i,l⟩ := protectedChoice o
  obtain ⟨j,m⟩ := h P
  refine ⟨max i j,fun s u _ k lσ => ?_⟩
  cases k
  change interp (menu s) (.all t) σ none z → interp (menu whole) (.all t) σ none z
  intro x
  exact False.elim (w (m s (enlarge (Nat.le_max_right _ _) u) _ .nil (more lσ o.1)
    (x L P (l _ (includedBefore (enlarge (Nat.le_max_left _ _) u))) f)))

theorem noBound (a : notices t z) : ¬ bounded 0 true t (init forest) z := by
  rintro ⟨n,h⟩
  have v : near n (omitOne n) := ⟨n,Nat.le_refl _,rfl⟩
  have g := (a (omitOne n)).mpr (fun l => l n rfl)
  exact (a whole).mp (h _ v _ .nil (initOK _) g) (fun _ => trivial)

end F17.FiniteExceptions
