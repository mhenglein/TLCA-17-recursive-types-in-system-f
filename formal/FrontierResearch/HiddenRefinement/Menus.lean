import FrontierResearch.HiddenRefinement.Detector

namespace F17.HiddenRefinement
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open Layered (run val low lowCan name seed large)
open FiniteSpecialisation (a)
open SimultaneousRetractions (V K N)

open Layered (probe stamp stampOk picks give probeClosed)
open Diagonal (vv validVV)

abbrev Family := Ty → D
def option (z : D) : Can := ⟨fun x => x = bot ∨ x = z,.inl rfl⟩
def reject : Can := ⟨fun x => x ≠ detect,dlive.symm⟩

/-- The choice of upper outsiders is kept fixed across all the deletions. -/
def menu (Z : Family) (S : Ty → Prop) : Policy := fun t i a C q =>
  (i = 2 → name a = C) ∧
  (i = 1 → ∃ d, t = stamp d ∧ a = large d ∧ q = reject ∧ ((¬ S d ∧ C = L d) ∨ breach d C)) ∧
  (i = 3 → a = .var 0 ∧ C = Tags.tiny ∧ ∃ d, q = option (Z d))

def full (Z) := menu Z (fun _ => False)
def less (Z) (d : Ty) := menu Z (fun t => t = d)

theorem available (Z S) : free (menu Z S) :=
  ⟨fun _ _ _ _ => ⟨by simp,by simp,by simp⟩,fun _ _ _ _ h => h.1 rfl⟩

theorem choose (Z S d) : menu Z S vv 3 (.var 0) Tags.tiny (option (Z d)) :=
  ⟨by simp,by simp,fun _ => ⟨rfl,rfl,d,rfl⟩⟩

theorem allHere (Z d) : full Z (stamp d) 1 (large d) (L d) reject :=
  ⟨by simp,fun _ => ⟨d,rfl,rfl,rfl,Or.inl ⟨by simp,rfl⟩⟩,by simp⟩

theorem stillHere {C d} (Z) (h : breach d C) : less Z d (stamp d) 1 (large d) C reject :=
  ⟨by simp,fun _ => ⟨d,rfl,rfl,rfl,Or.inr h⟩,by simp⟩

theorem bigger {Z d t i u C q} (h : less Z d t i u C q) : full Z t i u C q := by
  refine ⟨h.1,?_,h.2.2⟩
  intro e
  obtain ⟨l,v,g,r,b⟩ := h.2.1 e
  exact ⟨l,v,g,r,b.imp_left (fun a => ⟨by simp,a.2⟩)⟩

theorem absent {Z d t i u C q} (h : full Z t i u C q)
    (b : ¬ less Z d t i u C q) : t = stamp d ∧ i = 1 ∧ u = large d ∧ q = reject ∧ C = L d := by
  by_cases e : i = 1
  · obtain ⟨l,v,g,r,c⟩ := h.2.1 e
    rcases c with ⟨_,ec⟩|a
    · by_cases y : l = d
      · subst l; exact ⟨v,e,g,r,ec⟩
      exact False.elim (b ⟨h.1,fun _ => ⟨l,v,g,r,.inl ⟨y,ec⟩⟩,h.2.2⟩)
    exact False.elim (b ⟨h.1,fun _ => ⟨l,v,g,r,.inr a⟩,h.2.2⟩)
  exact False.elim (b ⟨h.1,fun f => (e f).elim,h.2.2⟩)

theorem stays {Z t i d C q} (h : full Z t i d C q) : less Z d t i d C q :=
  Classical.byContradiction fun b => Layered.notLarge d (absent h b).2.2.1

def box (t : Ty) := Ty.all (.arr (handler t) a)

theorem outsider {S : Ty → Prop} (Z d t) (k : ¬ S d) : ¬ tests (menu Z S) (box t) (probe d) := by
  intro p
  have w : menu Z S (stamp d) 1 (large d) (L d) reject :=
    ⟨by simp,fun _ => ⟨d,rfl,rfl,rfl,Or.inl ⟨k,rfl⟩⟩,by simp⟩
  have h := p _ (stampOk d) _ _ _ _ w detect dc (ordinary d t) (refined d t)
    bot cb (basic _ _ _ _ _)
  rw [picks,if_pos ⟨rfl,rfl⟩,give dc cb] at h
  exact h rfl

theorem inside {S : Ty → Prop} (Z d t) (pass : S d) : tests (menu Z S) (box t) (probe d) := by
  intro a _ i u C q h r cr _ pr k ck _
  rw [picks]
  split
  · next e =>
    obtain ⟨j,f,y,g,b⟩ := h.2.1 e.1
    have eq := Layered.inj (f.symm.trans e.2)
    subst j u q
    rw [give cr ck]
    change r ≠ detect
    intro er
    subst r
    exact fails (b.resolve_left (fun p => p.1 pass)) t pr
  rw [run,Tags.apBot,Tags.apBot]
  exact q.base

end F17.HiddenRefinement
