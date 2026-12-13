import FrontierResearch.FiniteSelectors.Law
import FrontierResearch.MixedSelectors.Inhabited

/-! A witness for every finite list. The order and multiplicity affect
the type, while the exact policy is indexed by arity, not by position. -/
namespace F17.FiniteSelectors.Carrier
open Diagonal ProperSubtree
open F17.Stream (liftClosed)

def line : List Nat → Nat → Ty
  | [], i => .var i
  | j :: J, i => .arr (sel j) (line J i)

def payload (u : Ty) := P (.arr u u)
def handler (u : Ty) := Ty.arr (payload u) (.var 0)
def body (u : Ty) := Ty.arr (handler u) (.var 0)
def M (J : List Nat) := Ty.all (body (line J 0))

theorem okLine (J) : (line J 0).ok 1 := by
  induction J with
  | nil => exact Nat.zero_lt_succ _
  | cons j _ h => exact ⟨Stream.larger (shape j).1,h⟩

theorem lifted (J i) : (line J i).liftAt 0 = line J (i+1) := by
  induction J with
  | nil => simp [line,Ty.liftAt]
  | cons j _ h => simp only [line,Ty.liftAt,liftClosed (shape j).1,h]

theorem openLine (J i) : ¬ (line J i).ok 0 := by
  induction J with
  | nil => simp [line,Ty.ok]
  | cons _ _ h => exact fun a => h a.2

theorem stillOpen (J i) : ¬ (line J i).ok i := by
  induction J with
  | nil => exact Nat.lt_irrefl _
  | cons _ _ h => exact fun a => h a.2

theorem checkLine (J i p) : check p (line J i) := by
  induction J with
  | nil => trivial
  | cons j _ h => exact ⟨(shape j).2.2 _,h⟩

theorem coversBare (s : Scope) (p) {t} (b : bare t) : covers s p t := by
  induction t generalizing p with
  | var => trivial
  | arr _ _ l r =>
    exact ⟨⟨fun o => False.elim (b.1.1 o),l _ b.1.2⟩,
      ⟨fun o => False.elim (b.2.1 o),r _ b.2.2⟩⟩
  | all _ h => exact ⟨fun o => False.elim (b.1 o),h _ b.2⟩

theorem coversLine (s : Scope) (p J i) :
    covers s p (line J i) ↔ ∀ j ∈ J, s (!p) (sel j) := by
  induction J with
  | nil => simp [line,covers]
  | cons j J h =>
    simp only [line,covers,List.forall_mem_cons,h]
    exact ⟨fun v => ⟨v.1.1 (shape j).1,v.2.2⟩,
      fun v => ⟨⟨fun _ => v.1,coversBare _ _ (shape j).2.1⟩,
        ⟨fun o => False.elim (openLine J i o),v.2⟩⟩⟩

theorem valid (J) : (M J).ok 0 :=
  ⟨⟨Pok (show Ty.ok 1 (.arr (line J 0) (line J 0)) from ⟨okLine J,okLine J⟩),
    Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩

theorem safeM (J) : check true (M J) := by
  simp [M,body,handler,payload,P,Ty.liftAt,lifted,check,checkLine]

theorem distinct (J j) : M J ≠ sel j := by
  cases j <;> simp [M,body,handler,sel,spine]

theorem freeM (J) : free J (M J) := fun j _ => distinct J j

/-- Necessary and sufficient for *any* sign-sensitive scope. -/
theorem signs (J) (s : Scope) : covers s true (M J) ↔
    (∀ j ∈ J, s true (sel j)) ∧ (∀ j ∈ J, s false (sel j)) := by
  simp [M,body,handler,payload,P,Ty.liftAt,lifted,covers,Ty.ok,openLine,stillOpen,coversLine]

theorem covered (J) : covers (scope J) true (M J) :=
  (signs J _).mpr ⟨fun j m => ⟨j,m,rfl⟩,fun j m => ⟨j,m,rfl⟩⟩

theorem sameSet {J J' : List Nat} (h : ∀ j, j ∈ J ↔ j ∈ J') (s : Scope) :
    covers s true (M J) ↔ covers s true (M J') := by
  simp only [signs,h]

theorem outside {J : List Nat} (m : 3 ∈ J) (i : 1 ∈ J) :
    (∀ l, ¬ covers (upward l) true (M J)) ∧
    (∀ t, ¬ covers (Exact.scope t) true (M J)) ∧
    ¬ covers MixedSelectors.scope true (M J) ∧ ¬ bare (M J) := by
  have k : ¬ covers MixedSelectors.scope true (M J) := by
    intro u
    obtain ⟨a,e⟩ := ((signs J _).mp u).1 3 m
    cases a
    · exact (by decide : sel 3 ≠ MixedSelectors.ty .one) e
    · exact (by decide : sel 3 ≠ MixedSelectors.ty .two) e
  refine ⟨fun _ p => (by decide : false ≠ true) (((signs J _).mp p).2 3 m).1,
    ?_,k,fun b => k (coversBare _ _ b)⟩
  intro t p
  have z := ((signs J _).mp p).1
  exact (by decide : 3 ≠ 1) (injective ((show sel 3 = t from z _ m).trans
    (show sel 1 = t from z _ i).symm))

theorem exclusion (J) {c r a f} (p : Has 0 [] c (.arr a (M J)))
    (v : Has 0 [] r (Interaction.recursion (M J) f)) : ¬ Algebra.Law (M J) c r :=
  finiteNoRule (valid J) (safeM J) (covered J) p v

end F17.FiniteSelectors.Carrier
