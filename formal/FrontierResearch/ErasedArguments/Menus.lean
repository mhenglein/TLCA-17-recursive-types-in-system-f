import FrontierResearch.ErasedArguments.Experiment

/-! On the selected side the lower answer must yield bottom in
the rest of the experiment. The new outer predicate uses the same
test after running the response on a prescribed tuple. -/
namespace F17.ErasedArguments
open SwappedModels Pure.Model
open Tags (bot cb)

open Tags (Can)
open FiniteSpecialisation.Relative (T)

def quietAt (f : D → D) : Can := ⟨fun x => x = bot ∨ f x = bot, .inl rfl⟩

def options (t e d n) (b : Bool) := pair (quietAt (remaining t e d n))
  (fun j => if j = b then quietAt (checkAt t e d n) else total)

def plans (t : Ty) (e d : Tm) : Nat → Bool → Plan
  | 0, b => leaf b
  | n+1, b => fun p =>
    match p with
    | [] => options t e d n b
    | j::q => plans t e d n j q

def pairedTest (t : Ty) (e d : Tm) : Plans where
  levels := plans t e d
  children _ _ _ := rfl
  paired := by
    intro n b
    funext p
    match p with
    | [] => rfl
    | [j] => cases b <;> cases j <;> rfl
    | _::_::_ => rfl

variable {t : Ty} {e d : Tm}

/-- At the top of a true node, the chosen handler must accept
the constant first map at the true child. -/
theorem lights {n : Nat}
    (darkBot : checkAt t e d n bot = bot)
    (passChild : J n (plans t e d n true) t (value t e n)) :
    J (n+1) (plans t e d (n+1) true) (T t) (probe n) := by
  let W := plans t e d (n+1) true
  intro x A cx h k ck pk
  rcases h with s|⟨s,rfl⟩
  · rw [shuts _ cx s]
    exact Can.base _
  rw [opens _ cx s ck]
  have p := root (leftRight true pk)
  rw [front,viewAdd,viewInit] at p
  let a := child (W []) true
  have j : pass n (side W true) (first t) (front base (front a init))
      (fixedJ t e n) := give _ _ passChild
  have v := p _ _ vz (any _ _ base) _ (vj t e n) j
    zero vz (allZero _ _ _ _) zero vz (allZero _ _ _ _)
  change attempt t e n (k n) = bot ∨ remaining t e d n (k n) = bot at v
  change k n = bot ∨ remaining t e d n (k n) = bot
  refine .inr (v.elim (fun eq => ?_) id)
  unfold remaining
  rw [eq]
  exact darkBot

/-- At a false node the actual fixed lower handler is accepted. -/
theorem admits {n : Nat}
    (dark : ∀ z, Closed z → J n (plans t e d n false) t z → checkAt t e d n z = bot) :
    pass (n+1) (plans t e d (n+1) false) (step t)
      (front (options t e d n false) init) (fixedK n) := by
  apply bothHandlers
  intro b z cz p
  cases b with
  | false => exact Or.inr (dark z cz p)
  | true => trivial

end F17.ErasedArguments
