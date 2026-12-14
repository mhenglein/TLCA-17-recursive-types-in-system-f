import FrontierResearch.HiddenRefinement.Restore
import FrontierResearch.SharedIteration.Example

/-! The actual final fields of the Joint and Binary packages can
detect every breach. Two finite H layers can already simulate the
separate membership patterns. -/
namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Tags (absD eval constFin closedAbs finAp)
open Tags.Boundary (finId)
open Diagonal (grow)

open FiniteSpecialisation.Relative (T)
open Layered (probe probeClosed identUp)

def store := absD fun _ => absD fun r => upTree (ap r bot)
theorem storageFin : Tags.Fin (fun r => upTree (ap r bot)) :=
  fun x z => makeFin x (.arr [] z)
theorem storageClosed : Closed store :=
  closedAbs (constFin _) fun _ _ => closedAbs storageFin fun _ h => upClosed (closedAp h _)

def slot (X K : Ty) := Ty.arr X (.arr (.arr K a) a)

theorem preserves (d X K) : low (slot X K) (add (L d)) store ∧
    refineAt (slot X K) (add (L d)) (add (L d)) store := by
  constructor
  · intro x cx _ r cr h
    rw [store,eval (constFin _) cx,eval storageFin cr]
    exact upPass (h _ cb (Tags.basic _ _ _ _))
  intro x cx _ _ r cr _ h
  rw [store,eval (constFin _) cx,eval storageFin cr]
  exact upPass (h _ cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _))

theorem separates {d C} (h : breach d C) (X K) :
    ¬ refineAt (slot X K) (add (L d)) (add C) store := by
  obtain ⟨y,c,l,u,v⟩ := h
  intro pass
  let r := absD (fun _ => y)
  have cr : Closed r := closedAbs (constFin _) (fun _ _ => c)
  have k := pass bot cb (Tags.basic _ _ _ _) (Layered.Refine.basic _ _ _ _)
    r cr (fun _ cx _ => by unfold r; rw [eval (constFin _) cx]; exact l)
    (fun _ cx _ _ => by unfold r; rw [eval (constFin _) cx]; exact u)
  rw [store,eval (constFin _) cb,eval storageFin cr,show ap r bot = y from eval (constFin _) cb] at k
  exact v k

def exposes (d t) :=
  low t (add (L d)) store ∧ refineAt t (add (L d)) (add (L d)) store ∧
    ∀ C, breach d C → ¬ refineAt t (add (L d)) (add C) store

theorem packages (d) :
    exposes d (FiniteSpecialisation.Joint.L a) ∧ exposes d (FiniteSpecialisation.Binary.L a) :=
  ⟨⟨(preserves d _ _).1,(preserves d _ _).2,fun _ h => separates h _ _⟩,
   ⟨(preserves d _ _).1,(preserves d _ _).2,fun _ h => separates h _ _⟩⟩

theorem twice (t) (f : Ty → Ty) (S) :
    tests (menu (fun i => probe (f i)) S) (T (T t)) (query identUp) ↔ ∃ i, S (f i) := by
  rw [selection (fun _ => probeClosed _)]
  exact exists_congr (fun _ => readProbe _ _ _ _)

theorem limit (t) : ¬ localized (T (T t)) := by
  intro h
  have v := h probe _ (cq identUp) (fun d => (twice t id _).mpr ⟨d,rfl⟩)
  exact (twice t id _).mp v |>.elim (fun _ b => b)

end F17.HiddenRefinement
