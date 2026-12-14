import FrontierResearch.ProperArguments.Boundary

/-! A fixed frame may impose an exact minimum although every
choice succeeds at the disputed body under an unrestricted menu. -/
namespace F17.ProperArguments
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project after)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)
open ChildChoices (up low plain plainLow noMark typeCopy applyCopy pull
  markers mark full every lower diag gates column point gateOut entry missing outside)
variable {m : Policy} {K L : Test → Prop} {X U V : Test} {e d : Tm} {f : Node → Node}
variable {σ : Assign} {x y z : SetD}
variable {r : Frame t}
open ChildChoices (test below)

variable {p : Bool}
open ChildChoices (stamp inject Matrix targets source gate entry markAt)

variable {b u : Ty} {k : Nat} {ρ : Nat → Nat} {D : Rows → Rows}

namespace Restriction

def O : Ty := .all (.var 0)
def N : Ty := .arr (.arr (.var 0) O) O
def A₀ := Ty.all N
def inner := Ty.arr A₀ N
def D₀ := Ty.all inner

def l := leaf 0
def l' := leaf 1
noncomputable def tag := markAt l
noncomputable def guard (z : Node) := forest.ty.code (single tag) z
noncomputable def atLeaf (x) := ask forest x l
noncomputable def demand (E : List Node) := forest.tm.code (bag (E.map atLeaf)) l

variable {z w : Node} {E : List Node}

theorem fail : ¬ (interp m O σ).holds (one l) := by
  intro h
  exact h _ _ (m.all least) l ⟨0,bottomType _,fitsEmpty _⟩

theorem arrowOne : (interp m (.arr s t) σ).holds (one (ask forest z w)) ↔
    ((interp m s σ).holds (one z) → (interp m t σ).holds (one w)) := by
  constructor
  · intro h v
    apply (interp m t σ).smaller _ (h _ v)
    rintro y p
    cases (show y = w from p)
    exact ⟨_,rfl,(fitsOne _ _).mpr rfl⟩
  intro k y q
  by_cases a : y z
  · apply (interp m t σ).smaller _ (k ((interp _ _ _).smaller (fun _ p =>
      (show _ = z from p).symm ▸ a) q))
    rintro u ⟨i,h,_⟩
    exact (codeEq forest.tm (show _ = ask forest z w from h)).2
  apply (interp m t σ).smaller _ (interp m t σ).empty
  rintro u ⟨i,h,b⟩
  have e := (codeEq forest.tm (show _ = ask forest z w from h)).1
  rw [e,fitsOne] at b
  exact a b

theorem guardOne : (interp (menu m K) (.all t) σ).holds (one (guard z)) ↔
    ∀ X, K X → (interp (menu m K) t (front X σ)).holds (one z) := by
  constructor
  · intro h X v
    apply (interp _ _ _).smaller _ (h _ _ (allowed (S:=every) v m))
    rintro y p
    cases (show y = z from p)
    exact ⟨_,rfl,(fitsOne _ _).mpr (mark.mpr trivial)⟩
  intro k L X p
  by_cases a : L tag
  · apply (interp _ _ _).smaller _ (k X (p.2 ⟨l,a⟩).2)
    rintro u ⟨i,h,_⟩
    exact (codeEq forest.ty (show _ = guard z from h)).2
  apply (interp _ t (front X σ)).smaller _ (interp _ _ _).empty
  rintro u ⟨i,h,b⟩
  have e := (codeEq forest.ty (show _ = guard z from h)).1
  rw [e,fitsOne] at b
  exact a b

def has (E : List Node) (X : Test) := ∃ z ∈ E, X.holds (one z)

theorem testN : (interp m N (front X σ)).holds (one (demand E)) ↔ has E X := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    let g := fun z => z ∈ E.map atLeaf
    have k : (interp m (.arr (.var 0) O) (front X σ)).holds g := by
      intro y v
      apply (interp _ O (front X σ)).smaller _ (interp _ _ _).empty
      rintro u ⟨i,h,b⟩
      obtain ⟨z,q,e⟩ := List.mem_map.mp h
      rw [(codeEq forest.tm e.symm).1,fitsOne] at b
      apply n
      exact ⟨z,q,X.smaller (fun w r => (show w = z from r).symm ▸ b) v⟩
    apply fail (m:=m) (σ:=front X σ)
    apply (interp _ _ _).smaller _ (h g k)
    intro z p
    cases (show z = l from p)
    exact ⟨_,rfl,(fitsAt _ _).mpr (fun _ u => u)⟩
  rintro ⟨z,q,v⟩ g p
  apply (interp m O (front X σ)).smaller _ (interp _ _ _).empty
  rintro u ⟨i,h,r⟩
  rw [(codeEq forest.tm (show _ = demand E from h)).1,fitsAt] at r
  have b := r _ (List.mem_map.mpr ⟨z,q,rfl⟩)
  have c := (interp m (.arr (.var 0) O) (front X σ)).smaller
    (x:=one (atLeaf z)) (fun y w => (show y = _ from w).symm ▸ b) p
  exact fail (arrowOne.mp c v)


def U₀ := misses (one l) ⟨l,rfl⟩
def both := has [l,l']
noncomputable def a₀ := guard (demand [l,l'])
noncomputable def d₀ := ask forest a₀ (demand [l])
noncomputable def d₁ := guard d₀
noncomputable def pair := ask forest a₀ (ask forest d₁ l)
noncomputable def frame : Frame (.arr A₀ (.arr D₀ O)) :=
  .arrow (one a₀) (.arrow (one d₁) (.poly (nothing _) (.done 0)))

theorem out : outside U₀ X ↔ X.holds (one l) := by
  constructor
  · rintro ⟨y,p,h⟩
    exact X.smaller (Classical.byContradiction p) h
  exact fun v => ⟨_,fun p => p (fun _ h => h),v⟩

theorem broad : extendsMenu (outside U₀) both :=
  fun _ h => ⟨l,by simp,out.mp h⟩

theorem wider : extendsMenu (plus (outside U₀) U₀) both := by
  rintro X (h|rfl)
  · exact broad _ h
  refine ⟨l',by simp,fun k => ?_⟩
  have : l = l' := k l rfl
  cases this

theorem first : (interp (menu m K) A₀ σ).holds (one a₀) ↔ extendsMenu K both := by
  rw [A₀,a₀,guardOne]
  exact forall_congr' fun _ => imp_congr_right fun _ => testN

theorem second : clause m K inner (one d₀) σ X ↔
    (extendsMenu K both → outside U₀ X) := by
  rw [clause,inner,d₀,arrowOne,first,testN,out]
  simp [has]

theorem last : (interp (menu m K) D₀ σ).holds (one d₁) ↔
    (extendsMenu K both → extendsMenu K (outside U₀)) := by
  rw [D₀,d₁,guardOne]
  exact ⟨fun h u _ v => second.mp (h _ v) u,fun h _ v => second.mpr (fun u => h u _ v)⟩

theorem passes : possible m frame (one pair) K ↔ extendsMenu K (outside U₀) := by
  constructor
  · intro p
    exact last.mp p.2.1 (first.mp p.1)
  intro h
  refine ⟨first.mpr (fun X k => broad _ (h X k)),last.mpr (fun _ => h),least,
    (menu m K).all _,?_⟩
  intro a
  apply a l
  refine ⟨0,?_,fitsEmpty _⟩
  rw [l,bottomType]
  exact ⟨_,⟨_,rfl,(fitsOne _ _).mpr rfl⟩,(fitsOne _ _).mpr rfl⟩

theorem memberOne (y z : Node) : member y (forest.tm.arg (ask forest y z)) := by
  rw [ask,forest.tm.left]
  exact ⟨[y],rfl,by simp⟩

theorem focus : focused frame (one pair) := by
  refine ⟨?_,?_,trivial⟩
  · intro y v;cases (show y = a₀ from v)
    exact ⟨pair,rfl,memberOne _ _⟩
  intro y v;cases (show y = d₁ from v)
  exact ⟨ask forest d₁ l,⟨_,rfl,(fitsOne _ _).mpr rfl⟩,memberOne _ _⟩

theorem counter (m) :
    focused frame (one pair) ∧ greatest (possible m frame (one pair)) (outside U₀) ∧
    (interp (menu m (plus (outside U₀) U₀)) A₀ base).holds (one a₀) ∧
    loses (interp (menu m (outside U₀)) D₀ base)
      (interp (menu m (plus (outside U₀) U₀)) D₀ base) (one d₁) ∧
    Site m U₀ inner (one d₀) base ∧
    ∀ X, clause m (fun _ => True) inner (one d₀) base X := by
  have n : ¬ outside U₀ U₀ := fun p => outsideIff.mp p (fun _ h => h)
  refine ⟨focus,⟨passes.mpr (fun _ p => p),fun _ => passes.mp⟩,first.mpr wider,
    ⟨last.mpr (fun _ _ p => p),fun h => n (last.mp h wider U₀ (.inr rfl))⟩,
    ⟨fun X p => second.mpr (fun _ => p),fun h => n (second.mp h broad)⟩,?_⟩
  intro X
  apply second.mpr
  intro k
  obtain ⟨z,_,h⟩ := k least trivial
  exact False.elim (h z rfl)


end Restriction
end F17.ProperArguments
