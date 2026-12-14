import FrontierResearch.ChildChoices.Reflect

/-! All slots must remain live in a single test. Their terminal
tokens cannot be supplied by constants or by the other slots. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
variable {m : Policy} {X U : Test} {K : Test → Prop} {x y z : Node}
variable {e d : Tm} {f : Node → Node}
variable {B C : Matrix} {r : Node → Node}

open PairedTraces (Rel view cross compare onSingles nilLeft leafLeft)
open EmptyPath (never absent emptyPath down emptySlot)
open TraceSubsets (rootAnswers passed sameName)

noncomputable def q (t : Ty) (f : Node → Node) (x y) := f (source t x y)

theorem coded (t x y) (R : Rel Nat Nat) :
    (view (fun _ _ => False) R).term (source t x y) (source t x y) ↔
      R (stamp x) (stamp x) := by
  let v := view (fun _ _ => False) R
  have c : v.term (gate t x y) (gate t x y) := by
    unfold gate
    rw [v.poly,onSingles]
    intro h;exact False.elim h
  constructor
  · intro h
    unfold source at h
    rw [v.poly,v.arrow,onSingles] at h
    exact (leafLeft _ _ _ _).mp (h (nilLeft _ _) c)
  exact fun h => rootAnswers h

theorem qHead (g : Select e d f) (t x y) : (q t f x y).1 = stamp x := by
  let R : Rel Nat Nat := fun a _ => a ≠ stamp x
  apply Classical.byContradiction
  intro h
  have u := (compare (view (fun _ _ => False) R) (g (source t x y)) (g (source t x y))).mpr
    (rootAnswers (R:=R) h)
  exact (coded _ _ _ R).mp u rfl

theorem qSpine (g : Select e d f) (t x y) : emptyPath (q t f x y) := by
  have a : absent (q t f x y) := fun h =>
    (coded _ _ _ (fun _ _ => False)).mp ((compare never (g _) (g _)).mpr h)
  exact fun _ u => (emptySlot (down a u)).1

noncomputable def test (t e f) := thin e f (input t diag)
def except (x : Node) : Matrix := fun i y => i ≠ x ∧ y = i

theorem without (m t x) : (J (narrow m t) (T t)).holds (input t (except x)) :=
  passMissing (x:=x) _ _ (fun ⟨_,e,_⟩ => e rfl)

theorem live {v b R} (a : Embeds 0 (T t) t e d) (g : Select e d f)
    (h : Drive (narrow m t) t base v b R) (u : ¬ R.holds (project v b (test t e f))) (x) :
    v (q t f x x) ∧ (b (q t f x x)).1 = stamp x ∧
      ¬ project v b (call (closed e) (input t (except x))) (b (q t f x x)) := by
  have p := passed h (program a.code _ _ (without m t x))
  have l : v (q t f x x) ∧
      ¬ project v b (call (closed e) (input t (except x))) (b (q t f x x)) := by
    apply Classical.byContradiction;intro k
    apply u
    apply R.smaller _ p
    rintro z ⟨w,j,o,rfl⟩
    rcases j with j|⟨_,⟨i,y,j,rfl⟩,rfl⟩
    · exact ⟨w,TraceSubsets.inside g _ w (.inl j),o,rfl⟩
    change y = i at j;subst y
    by_cases r : i = x
    · subst i;exact Classical.byContradiction fun s => k ⟨o,s⟩
    exact ⟨_,TraceSubsets.inside g _ _ (.inr ⟨_,⟨i,i,⟨r,rfl⟩,rfl⟩,rfl⟩),o,rfl⟩
  exact ⟨l.1,(sameName h _).trans (qHead g _ _ _),l.2⟩

end F17.ChildChoices
