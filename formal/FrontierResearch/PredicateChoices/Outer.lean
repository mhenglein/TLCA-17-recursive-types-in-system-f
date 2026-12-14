import FrontierResearch.PredicateChoices.Field

namespace F17.PredicateChoices.Field
open Pure.Model Diagonal
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval extendAt initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open MenuDiagonal (atTag tagged tagGood J)
open MenuDiagonal.Field (Q N)
open PositiveRequests (atCode)

def wrap (d : Nat) (y f : D) := absD fun _ => absD fun l => ap f (compare d l y)
def inside d y := atTag (tag d 1) (absD (wrap d y))
def trial d y := absD fun _ => absD fun h => ap h (inside d y)

theorem wrapFin (d y) : Tags.Fin (wrap d y) :=
  fun x a => finAp finId (constFin (compare d (hull (dom (cod a))) y)) x (cod (cod a))

theorem wrapped (d y f) : Tags.Fin (fun l => ap f (compare d l y)) :=
  finAp (constFin _) (compareFin _ finId (constFin _))

theorem insideGood (d y) : Closed (inside d y) :=
  tagGood _ (closedAbs (wrapFin _ _) fun _ t =>
    closedAbs (constFin _) fun _ _ => closedAbs (wrapped _ _ _) fun _ _ => closedAp t _)

theorem runInside (d y i) {f g l} (u : Closed f) (v : Closed g) (a : Closed l) :
    ap (ap (ap (ap (inside d y) (code i)) f) g) l =
      if i = tag d 1 then ap f (compare d l y) else bot := by
  rw [inside,atTag,atCode]
  split
  · rw [eval (wrapFin _ _) u,wrap,eval (constFin _) v,eval (wrapped _ _ _) a]
  rw [Tags.apBot,Tags.apBot,Tags.apBot]

theorem trialGood (d y) : Closed (trial d y) :=
  closedAbs (constFin _) fun _ _ => closedAbs (finAp finId (constFin _)) fun _ v => closedAp v _

theorem trialFin (d) {y} (u : Tags.Fin y) : Tags.Fin (fun x => trial d (y x)) := by
  have t : Tags.Fin (fun x => inside d (y x)) :=
    tagged _ fun x a =>
      finAp (constFin (hull (dom a)))
        (compareFin d (constFin (hull (dom (cod (cod a))))) u) x (cod (cod (cod a)))
  exact fun x a => finAp (constFin (hull (dom (cod a)))) t x (cod (cod a))

def call (d y q) := ap (ap (ap (ap q (code (tag d 1))) identity) bot) y

theorem callFin (d y) : Tags.Fin (call d y) :=
  finAp (finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)) (constFin _)

theorem detect {W d M} (w : exactLabels W d M) {y : D} (a : Closed y) (L) (z)
    (b : ∀ A σ, holds W L (extendAt 0 (U d 1 A) σ) y ↔ ¬ win M z 0 A) :
    J W (N L) (trial d y) ↔ demand M 0 z := by
  constructor
  · intro t A
    apply Classical.byContradiction
    intro g
    have c : Closed (absD (call d y)) := closedAbs (callFin _ _) fun _ v =>
      closedAp (closedAp (closedAp (closedAp v _) _) _) _
    have e := t _ (legal d 1) (U d 1 A) ((w 1 _).mpr ⟨A,rfl⟩) _ c (by
      intro q e l
      rw [eval (callFin _ _) e]
      apply l _ (legal d 1) _ ((w 1 _).mpr ⟨A,rfl⟩) identity ci _ bot cb (basic _ _ _) y a
      · exact (b A _).mpr g
      intro x u h
      rw [Joins.identity,eval finId u]
      exact h)
    rw [trial,eval (constFin _) (show Closed (code (tag d 1)) from cp _),
      eval (finAp finId (constFin _)) c,eval (callFin _ _) (insideGood _ _),
      call,runInside _ _ _ ci cb a,if_pos rfl,Joins.identity,
      eval finId (compareGood d a a)] at e
    exact (compareAt d 1 A a).mp e rfl
  intro p t _ r _ h c k
  rw [trial,eval (constFin _) (show Closed (code t) from cp _),
    eval (finAp finId (constFin _)) c]
  apply k _ (insideGood _ _)
  intro i _ q g f u j v e _ l s m
  rw [runInside _ _ _ u e s]
  split
  next eq =>
    subst i
    obtain ⟨A,rfl⟩ := (w _ _).mp g
    apply j _ (compareGood d s a)
    apply (compareAt d 1 A s).mpr
    rintro rfl
    exact (b A _).mp m (p A)
  exact r.base

end F17.PredicateChoices.Field
