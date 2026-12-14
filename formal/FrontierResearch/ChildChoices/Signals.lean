import FrontierResearch.ChildChoices.Cover

/-! In one policy every type can carry infinitely many independent
bits. Opposite signals share their guard. Distinct guards conflict
at every single legal type instantiation. -/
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

variable {v : SetD} {b : Node → Node} {R : Test} {S Y : SetD}
open TraceSubsets (passed sameName inside monotone)


def sparse : Test where
  holds x := ∀ a b, x a → x b → a = b
  empty _ _ h := False.elim h
  smaller p h a b u v := h a b (p _ u) (p _ v)

def signals : Policy where
  permits L X := L = nothing _ ∨ (∃ i, L = one i) ∧ X = sparse
  all _ := .inl rfl

theorem focused {L} (k : signals.permits L X) {i} (u : L i) : L = one i ∧ X = sparse := by
  rcases k with rfl|⟨⟨j,rfl⟩,rfl⟩
  · exact False.elim u
  cases u;exact ⟨rfl,rfl⟩

noncomputable def line : Ty → Nat → Node → Node
  | .var _, _, z => z
  | .arr _ t, i, z => forest.tm.code 0 (line t i z)
  | .all t, i, z => forest.ty.code (single i) (line t i z)

noncomputable def lines (t : Ty) (D : Nat → SetD) : SetD :=
  fun q => ∃ i x, D i x ∧ q = line t i x

noncomputable def block (t : Ty) (i : Nat) (S : SetD) : SetD :=
  pushSet (line t i) S

theorem lineCall (t a D y) :
    call (lines (.arr a t) D) y = lines t D := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨i,x,w,e⟩,_⟩
    exact ⟨i,x,w,(codeEq forest.tm e).2⟩
  rintro ⟨i,x,w,rfl⟩
  exact ⟨0,⟨i,x,w,rfl⟩,fitsEmpty _⟩

theorem lineAt (t D i) :
    atType (lines (.all t) D) (one i) = block t i (D i) := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨j,x,w,e⟩,a⟩
    obtain ⟨rfl,r⟩ := codeEq forest.ty e
    have d : j = i := (fitsOne _ _).mp a
    subst j
    exact ⟨x,w,r⟩
  rintro ⟨x,w,rfl⟩
  exact ⟨single i,⟨i,x,w,rfl⟩,(fitsOne _ _).mpr rfl⟩

theorem lineNone (t D) :
    atType (lines (.all t) D) (nothing _) = nothing _ := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨j,x,w,e⟩,a⟩
    obtain ⟨rfl,_⟩ := codeEq forest.ty e
    exact (fitsOne _ _).mp a
  exact False.elim

theorem signalAt {n} {σ : Assign} (o : t.ok n) (l : ∀ j, j < n → σ j = sparse) (i S) :
    (interp signals t σ).holds (block t i S) ↔ sparse.holds S := by
  induction t generalizing n σ with
  | var j =>
    have a : block (.var j) i S = S := by
      funext z;simp [block,pushSet,line]
    rw [interp,l j o,a]
  | arr a t _ ih =>
    rw [interp]
    have c (y) : call (block (.arr a t) i S) y = block t i S := by
      funext z;apply propext
      constructor
      · rintro ⟨k,⟨x,w,e⟩,_⟩
        exact ⟨x,w,(codeEq forest.tm e).2⟩
      rintro ⟨x,w,rfl⟩
      exact ⟨0,⟨x,w,rfl⟩,fitsEmpty _⟩
    constructor
    · intro h
      have v := h _ (interp _ _ _).empty
      rw [c] at v;exact (ih o.2 l).mp v
    intro h y _
    rw [c];exact (ih o.2 l).mpr h
  | all t ih =>
    rw [interp]
    have j : ∀ k, k < n+1 → front sparse σ k = sparse := by
      rintro (_|k) e
      · rfl
      exact l k (by omega)
    have c {L : SetL} (e : L i) :
        atType (block (.all t) i S) L = block t i S := by
      funext z;apply propext
      constructor
      · rintro ⟨k,⟨x,w,r⟩,_⟩
        exact ⟨x,w,(codeEq forest.ty r).2⟩
      rintro ⟨x,w,rfl⟩
      exact ⟨_,⟨x,w,rfl⟩,(fitsOne _ _).mpr e⟩
    constructor
    · intro h
      have a := h (one i) sparse (.inr ⟨⟨i,rfl⟩,rfl⟩)
      rw [c (L:=one i) rfl] at a
      exact (ih o j).mp a
    intro h L X e
    by_cases k : L i
    · obtain ⟨_,rfl⟩ := focused e k
      rw [c k];exact (ih o j).mpr h
    apply (interp _ _ _).smaller _ (interp _ _ _).empty
    rintro z ⟨a,⟨x,_,r⟩,v⟩
    obtain ⟨rfl,_⟩ := codeEq forest.ty r
    exact False.elim (k ((fitsOne _ _).mp v))


theorem independentBits (o : t.ok 0) (D) :
    (J signals t).holds (lines t D) ↔ ∀ i, sparse.holds (D i) := by
  induction t with
  | var i => exact False.elim (Nat.not_lt_zero i o)
  | arr a b _ ih =>
    unfold J;rw [interp]
    constructor
    · intro h
      have k := h _ (interp _ _ _).empty
      rw [lineCall] at k;exact (ih o.2).mp k
    intro h y _
    rw [lineCall];exact (ih o.2).mpr h
  | all t =>
    have c (i) := signalAt (t:=t) (σ:=front sparse base) (n:=1) o
      (by rintro (_|k) u;rfl;omega) i (D i)
    unfold J;rw [interp]
    constructor
    · intro h i
      have u := h (one i) sparse (.inr ⟨⟨i,rfl⟩,rfl⟩)
      rw [lineAt] at u;exact (c _).mp u
    rintro h L X (rfl|⟨⟨i,rfl⟩,rfl⟩)
    · rw [lineNone];exact (interp _ _ _).empty
    rw [lineAt];exact (c _).mpr (h _)

theorem lineName (t i z) : (line t i z).1 = z.1 := by
  induction t with
  | var => rfl
  | arr a t _ ih => exact ih
  | all t ih => exact ih

end F17.ChildChoices
