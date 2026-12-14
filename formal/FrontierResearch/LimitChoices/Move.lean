import FrontierResearch.LimitChoices.Parameter

/-! Relocate the answers at the first result-path universal.
An initial segment of arrow arguments is permitted. -/
namespace F17.LimitChoices
open Pure.Model Diagonal
open Tags (Can initial ap absD closedAp closedAbs constFin finAp eval bot cb cp)
open Tags.Boundary (finId)
open PositiveRequests (dispatch atCode)

abbrev Route := Ty → Option Ty

def fetch (f : Route) (x : D) (i : Ty) : D :=
  match f i with
  | none => bot
  | some j => ap x (code j)

def move (f : Route) : Ty → D → D
  | .var _, _ => bot
  | .arr _ b, x => absD (fun u => move f b (ap x u))
  | .all _, x => dispatch (fetch f x)

theorem moveFin (f t) {x} (h : Tags.Fin x) : Tags.Fin (fun z => move f t (x z)) := by
  induction t generalizing x with
  | var => exact constFin _
  | arr _ _ _ ih =>
    intro z a
    exact ih (finAp h (constFin (hull (dom a)))) z (cod a)
  | all =>
    rintro z a ⟨i,u,v⟩
    have k : Tags.Fin (fun y => fetch f (x y) i) := by
      unfold fetch
      cases f i with
      | none => exact constFin _
      | some j => exact finAp h (constFin _)
    obtain ⟨l,p,s⟩ := k z _ v
    exact ⟨l,p,fun y t => ⟨i,u,s y t⟩⟩

theorem moveClosed (f t) {x} (h : Closed x) : Closed (move f t x) := by
  induction t generalizing x with
  | var => exact cb
  | arr _ _ _ ih =>
    exact closedAbs (moveFin _ _ (finAp (constFin _) finId)) (fun _ _ => ih (closedAp h _))
  | all =>
    apply PositiveRequests.closed
    intro i
    unfold fetch
    split
    · exact cb
    exact closedAp h _

def view (W : Policy) (S : Ty → Prop) : Ty → D → Prop
  | .var _, _ => True
  | .arr a b, x => ∀ u, Closed u → holds W a initial u → view W S b (ap x u)
  | .all t, x => ∀ i : Ty, i.ok 0 → S i → ∀ q, W i q →
      holds W t (Tags.extendAt 0 q initial) (ap x (code i))

structure Moves (W : Policy) (S : Ty → Prop) (f : Route) : Prop where
  off : ∀ i : Ty, i.ok 0 → S i → f i = none
  sound : ∀ i : Ty, i.ok 0 → ∀ q, W i q → ∀ j, f i = some j → j.ok 0 ∧ W j q
  covers : ∀ j : Ty, j.ok 0 → ∀ q, W j q → ∃ i : Ty, i.ok 0 ∧ W i q ∧ f i = some j

variable {W : Policy} {S : Ty → Prop} {f : Route} {n : Ty} {x : D}

theorem viewBase (W S n) : view W S n bot := by
  induction n with
  | var => trivial
  | arr _ _ _ ih =>
    intro x _ _
    rw [Tags.apBot]
    exact ih
  | all =>
    intro i _ _ q _
    rw [Tags.apBot]
    exact basic _ _ _

theorem restricted (W S n) {x} (h : (J W n).holds x) : view W S n x := by
  induction n generalizing x with
  | var => trivial
  | arr _ _ _ ih => exact fun u g v => ih (h u g v)
  | all => exact fun i o _ => h i o

theorem moved (h : Moves W S f) (o : n.ok 0) (a : Closed x) :
    ((J W n).holds (move f n x) ↔ (J W n).holds x) ∧ view W S n (move f n x) := by
  change (holds W n initial _ ↔ holds W n initial _) ∧ _
  induction n generalizing x with
  | var i => exact False.elim (Nat.not_lt_zero i o)
  | arr u t _ ih =>
    have r {v} (c : Closed v) :
        ap (move f (.arr u t) x) v = move f t (ap x v) :=
      eval (moveFin f t (finAp (constFin x) finId)) c
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro y v c p
      have k := y v c p
      rw [r c] at k
      exact (ih o.2 (closedAp a v)).1.mp k
    · intro y v c p
      rw [r c]
      exact (ih o.2 (closedAp a v)).1.mpr (y v c p)
    intro v c _
    rw [r c]
    exact (ih o.2 (closedAp a v)).2
  | all t =>
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a j oj q u
      obtain ⟨i,oi,v,e⟩ := h.covers j oj q u
      have p := a i oi q v
      rwa [move,atCode,fetch,e] at p
    · intro a i oi q u
      rw [move,atCode,fetch]
      cases e : f i with
      | none => exact basic _ _ _
      | some j =>
        obtain ⟨oj,v⟩ := h.sound i oi q u j e
        exact a j oj q v
    intro i oi k q _
    rw [move,atCode,fetch,h.off i oi k]
    exact basic _ _ _

end F17.LimitChoices
