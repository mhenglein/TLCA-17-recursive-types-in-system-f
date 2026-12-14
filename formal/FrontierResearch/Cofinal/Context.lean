import FrontierResearch.Cofinal.Probe

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! In ΓD only the outer handler can lose membership. Even the child
and the open input retain their entire types. -/
open FiniteSpecialisation.Joint
open Tags (val)
def avoid (k : Nat) : Tm → Bool
  | .var i => i != k
  | .app f x => avoid k f && avoid k x
  | .lam _ b => avoid (k+1) b
  | .gen b | .inst b _ => avoid k b

theorem unchanged {m k ζ s s'} (p : avoid k m = true)
    (e : ∀ i, i ≠ k → s i = s' i) : val m ζ s = val m ζ s' := by
  induction m generalizing k ζ s s' with
  | var i => exact e i (by simpa [avoid] using p)
  | app f x a b =>
    simp only [avoid,Bool.and_eq_true] at p
    rw [val,val,a p.1 e,b p.2 e]
  | inst f t a => rw [val,val,a p e]
  | gen f a =>
    rw [val,val]
    apply Tags.absEq
    intro u _
    exact a p e
  | lam t f a =>
    rw [val,val]
    apply Tags.absEq
    intro u _
    apply a (k := k+1) p
    intro i ne
    cases i with
    | zero => rfl
    | succ i => exact e i (by omega)

/-- Pick the restricted tag after the four outer type tags. -/
def Fresh (ζ : Env) (j : Nat) :=
  ∀ i, i < 4 → ∃ l, ζ i = codes.get l ∧ l ≠ j+1

theorem chooseFresh {ζ} (l : Tags.Allowed codes allTags ζ) : ∃ j, Fresh ζ j := by
  obtain ⟨w,_,a⟩ := l 0
  obtain ⟨x,_,b⟩ := l 1
  obtain ⟨y,_,c⟩ := l 2
  obtain ⟨z,_,d⟩ := l 3
  refine ⟨w+x+y+z,?_⟩
  intro i h
  have u : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · exact ⟨w,a,by omega⟩
  · exact ⟨x,b,by omega⟩
  · exact ⟨y,c,by omega⟩
  · exact ⟨z,d,by omega⟩

theorem Fresh.agrees {ζ j} (f : Fresh ζ j) (σ) : Agrees j 4 ζ σ := by
  intro i p
  obtain ⟨l,e,h⟩ := f i p
  exact ⟨l,e,fun q => False.elim (h q)⟩

/-- The tenth slot is h. Its argument Q A has the critical quantifier. -/
theorem context {π ζ s j} (v : Good π ΓD ζ s) {s' : Env}
    (e : ∀ i, i ≠ 9 → s i = s' i) (ph : holds j (H (.var 3)) π (s' 9)) :
    Matches j π ΓD s' := by
  intro i t u
  by_cases eq : i = 9
  · subst i
    change some (H (.var 3)) = some t at u
    cases u
    exact ph
  rw [← e i eq]
  have p := v.p i _ u
  have b : i < 11 := (List.getElem?_eq_some_iff.mp u).choose
  match i with
  | 0 => cases u; exact op p
  | 1 => cases u; exact p
  | 2 => cases u; exact p
  | 3 => cases u; exact p
  | 4 => cases u; exact child p
  | 5 => cases u; exact iter p
  | 6 => cases u; exact op p
  | 7 => cases u; exact p
  | 8 => cases u; exact p
  | 9 => contradiction
  | 10 => cases u; exact input p
  | i+11 => omega

theorem without {π ζ s j m t} (v : Good π ΓD ζ s) (fresh : Fresh ζ j)
    (ht : Has 4 ΓD m t) (absent : avoid 9 m = true) :
    holds j t π (val m ζ s) := by
  let r : Env := fun i => if i = 9 then bot else s i
  have eq : ∀ i, i ≠ 9 → s i = r i := fun i h => (if_neg h).symm
  have c : Valid r := by
    intro i
    unfold r
    split
    · exact cb
    · exact v.r _
  rw [unchanged absent eq]
  exact sound ht v.g c (fresh.agrees _) (context v eq (basic _ _ _))

theorem lost {t π ζ s j m} (v : Good (add (name (large t)) π) ΓD ζ s)
    (fresh : Fresh ζ j) (ht : Has 4 ΓD m (H a)) (eq : val m ζ s = ReplyFinite.handler) :
    ¬ holds j (H (.var 3)) (add (name (large t)) π) (s 9) := by
  intro h
  have p := sound ht v.g v.r (fresh.agrees _) (context v (fun _ _ => rfl) h)
  rw [eq] at p
  exact fails _ _ _ p

end F17.Cofinal
