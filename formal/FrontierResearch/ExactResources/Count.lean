import FrontierResearch.ExactResources.Application
import FrontierResearch.SimultaneousRetractions.Count

/-! A countable source of slots. Move entire chains starting
with a nonempty bag and fix the complementary empty-bag pairs. -/
namespace F17.ExactResources

open SimultaneousRetractions (pair parts)

variable {A B : Type}

def Counts (A : Type) := ∃ f : A → Nat, Function.Injective f

def codeList (f : A → Nat) : List A → Nat
  | [] => 0
  | x::l => pair (f x) (codeList f l)+1

theorem listInj {f : A → Nat} (h : Function.Injective f) : Function.Injective (codeList f) := by
  intro l
  induction l with
  | nil => intro r; cases r <;> simp [codeList]
  | cons a l ih =>
    intro r e
    cases r with
    | nil => simp [codeList] at e
    | cons b r =>
      obtain ⟨i,j⟩ := parts (Nat.succ.inj e)
      rw [h i,ih j]

theorem bags (a : Counts A) : Counts (Bag A) := by
  obtain ⟨f,h⟩ := a
  let repr x := Classical.choose (listRep (A := A) x)
  have e (x) : bag (repr x) = x := Classical.choose_spec (listRep _)
  refine ⟨fun x => codeList f (repr x),fun {x y} v => ?_⟩
  exact (e x).symm.trans ((congrArg bag (listInj h v)).trans (e y))

theorem counted (a : Counts A) (b : Counts B) : Counts (A × B) := by
  obtain ⟨f,h⟩ := a
  obtain ⟨g,k⟩ := b
  exact ⟨fun x => pair (f x.1) (g x.2),fun _ _ e =>
    Prod.ext (h (parts e).1) (k (parts e).2)⟩

theorem naturals : Counts Nat := ⟨id,fun _ _ h => h⟩
def codeInt : Int → Nat
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1
theorem integers : Counts Int := by
  refine ⟨codeInt,?_⟩
  intro i j h
  cases i <;> cases j <;> simp [codeInt] at * <;> omega

inductive shiftedPair (f : Bag A × B → B) : Bag A × B → Prop where
  | initial {x} (h : x.1 ≠ 0) : shiftedPair f x
  | more {x} (h : shiftedPair f x) : shiftedPair f (0,f x)

open Classical in
noncomputable def move (f : Bag A × B → B) (x) :=
  if shiftedPair f x then f x else x.2

theorem unmoved {f : Bag A × B → B} {x} (u : ¬ shiftedPair f x) : x = (0,x.2) :=
  Prod.ext (Classical.byContradiction fun h => u (.initial h)) rfl

theorem separate {f : Bag A × B → B} {x y} (a : shiftedPair f x)
    (b : ¬ shiftedPair f y) (e : f x = y.2) : False := by
  apply b
  rw [unmoved b,← e]
  exact .more a

theorem moveInj {f : Bag A × B → B} (h : Function.Injective f) :
    Function.Injective (move f) := by
  intro x y e
  unfold move at e
  split at e <;> split at e
  · exact h e
  · exact False.elim (separate (by assumption) (by assumption) e)
  · exact False.elim (separate (by assumption) (by assumption) e.symm)
  rename_i a b
  rw [unmoved a,unmoved b,e]

theorem moveSurj (f : Bag A × B → B) (b) : ∃ x, move f x = b := by
  by_cases e : shiftedPair f (0,b)
  · generalize h : ((0 : Bag A),b) = y at e
    cases e with
    | initial v => subst y; exact False.elim (v rfl)
    | more u => exact ⟨_,(if_pos u).trans (Prod.mk.inj h).2.symm⟩
  exact ⟨(0,b),if_neg e⟩

noncomputable def makeSlot (f : Bag A × B → B) (h : Function.Injective f) : Slot A B :=
  let pre b := Classical.choose (moveSurj f b)
  have r b : move f (pre b) = b := Classical.choose_spec (moveSurj f b)
  have l x : pre (move f x) = x := moveInj h (r _)
  { code := fun a b => move f (a,b)
    arg := fun b => (pre b).1
    result := fun b => (pre b).2
    left := fun a b => congrArg Prod.fst (l (a,b))
    right := fun a b => congrArg Prod.snd (l (a,b))
    eta := r }

theorem existsSlot (a : Counts A) : Nonempty (Slot A Nat) := by
  obtain ⟨f,h⟩ := counted (bags a) naturals
  exact ⟨makeSlot f h⟩

end F17.ExactResources
