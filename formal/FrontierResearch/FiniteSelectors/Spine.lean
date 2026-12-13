import FrontierResearch.MixedSelectors.Arrows
import FrontierResearch.SelectorUnions.Law

/-! A selector takes s inputs, including the case of no inputs.
The finite list J specifies the tags at which testing is restricted.
It may be empty or have repetitions. -/
namespace F17.FiniteSelectors
open Pure.Model Diagonal
open Tags (ap bot apBot closedAp Can initial extendAt)
open Height (sub)
open SelectorUnions (Increasing limit limitAp)

def spine : Nat → Ty
  | 0 => .var 0
  | s+1 => .arr (.var 0) (spine s)

def sel (s : Nat) := Ty.all (spine s)
def free (J : List Nat) (t : Ty) := ∀ j ∈ J, t ≠ sel j

theorem injective {s j} (e : sel s = sel j) : s = j := by
  have h : spine s = spine j := Ty.all.inj e
  clear e
  induction s generalizing j with
  | zero => cases j <;> simp_all [spine]
  | succ s ih =>
    cases j with
    | zero => simp [spine] at h
    | succ j => exact congrArg Nat.succ (ih (Ty.arr.inj h).2)

theorem spineShape (s) : (spine s).ok 1 ∧ ¬ (spine s).ok 0 ∧ bare (spine s) ∧
    safe 0 (spine s) ∧ ∀ p, check p (spine s) := by
  induction s with
  | zero => simp [spine,Ty.ok,bare,safe,check]
  | succ s ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    simp [spine,Ty.ok,bare,safe,check,Instances.sign,a,b,c,d,e]

theorem shape (s) : (sel s).ok 0 ∧ bare (sel s) ∧ ∀ p, check p (sel s) := by
  obtain ⟨a,b,c,d,e⟩ := spineShape s
  exact ⟨a,⟨b,c⟩,fun p => ⟨fun _ => d,e p⟩⟩

theorem fresh (J : List Nat) (n : Ty) : ∃ t, Ty.ok 0 t ∧ t ≠ n ∧ free J t := by
  obtain ⟨t,u,v⟩ := ProperSubtree.spare (n :: J.map sel)
  exact ⟨t,u,fun e => v (List.mem_cons.mpr (.inl e)),
    fun j h e => v (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j,h,e.symm⟩)))⟩

def run (f : D) : List D → D
  | [] => f
  | x :: xs => run (ap f x) xs

def act (f : D) (t : Ty) (xs : List D) := run (ap f (code t)) xs
def inputs (P : D → Prop) (xs : List D) := ∀ x ∈ xs, P x

theorem monoRun {f g} (p : sub f g) (xs) : sub (run f xs) (run g xs) := by
  induction xs generalizing f g with
  | nil => exact p
  | cons x xs ih => exact ih (p.app (.refl x))

theorem incAct {u} (p : Increasing u) (t xs) : Increasing (fun i => act (u i) t xs) :=
  fun _ _ h => monoRun ((p h).app (.refl _)) xs

theorem limitRun (u xs) : run (limit u) xs = limit (fun i => run (u i) xs) := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    simp only [run,limitAp]
    exact ih _

theorem limitAct (u t xs) : act (limit u) t xs = limit (fun i => act (u i) t xs) := by
  unfold act
  rw [limitAp,limitRun]

theorem bottomAct (t xs) : act bot t xs = bot := by
  simp only [act,apBot]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [run,apBot,ih]

theorem closedRun {f} (p : Closed f) (xs) : Closed (run f xs) := by
  induction xs generalizing f with
  | nil => exact p
  | cons x xs ih => exact ih (closedAp p x)

theorem spineTest (W : Policy) (s) (q : Can) (h : D) :
    holds W (spine s) (extendAt 0 q initial) h ↔
      ∀ xs : List D, xs.length = s → inputs Closed xs → inputs q.holds xs → q.holds (run h xs) := by
  induction s generalizing h with
  | zero =>
    constructor
    · intro a xs l _ _
      cases xs with
      | nil => exact a
      | cons => simp at l
    · intro a
      exact a [] rfl (by simp [inputs]) (by simp [inputs])
  | succ s ih =>
    constructor
    · intro a xs l c v
      cases xs with
      | nil => simp at l
      | cons x xs =>
        exact (ih _).mp (a x (c x (by simp)) (v x (by simp))) xs (Nat.succ.inj l)
          (fun y m => c y (List.mem_cons_of_mem _ m)) (fun y m => v y (List.mem_cons_of_mem _ m))
    · intro a x c v
      apply (ih _).mpr
      intro xs l d u
      exact a (x :: xs) (congrArg Nat.succ l) (by simp only [inputs,List.forall_mem_cons]; exact ⟨c,d⟩) (by
        change q.holds x at v
        simp only [inputs,List.forall_mem_cons]; exact ⟨v,u⟩)

theorem meaning (W s f) :
    holds W (sel s) initial f ↔
      ∀ t, Ty.ok 0 t → ∀ q, W t q → ∀ xs : List D, xs.length = s → inputs Closed xs →
        inputs q.holds xs → q.holds (act f t xs) :=
  ⟨fun h t o q v => (spineTest W s q _).mp (h t o q v),
    fun h t o q v => (spineTest W s q _).mpr (h t o q v)⟩

end F17.FiniteSelectors
