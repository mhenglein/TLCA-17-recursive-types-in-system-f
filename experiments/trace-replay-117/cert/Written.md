# cert/Written.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Components
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- A written binder is identified here by the type at the head
    of its own spine and its mixed elimination position. All edges
    below are witnessed in the written syntax, before instantiation. -/
structure Site where
  ty : Ty
  pos : Nat
  deriving DecidableEq

inductive Domain : Ty → Nat → Ty → Prop where
  | here {a d} : Domain (.arr a d) 0 a
  | arr {a d k u} : Domain d k u → Domain (.arr a d) (k+1) u
  | all {d k u} : Domain d k u → Domain (.all d) (k+1) u

theorem Domain.small {d k u} (h : Domain d k u) : sizeOf u < sizeOf d := by
  induction h <;> simp <;> omega

theorem Domain.pick {d k u p c j s l z} (h : Domain d k u)
    (walk : Transfers p c d j s l z) :
    ∃ a w, Pick (showEnv s) d (drop l) k u a w := by
  induction h generalizing j s l z with
  | here => cases walk; exact ⟨_,_,.here⟩
  | arr _ ih =>
    cases walk with
    | arg sub =>
      obtain ⟨_,_,pick⟩ := ih sub
      exact ⟨_,_,.later pick⟩
  | all _ ih =>
    cases walk with
    | inst fr _ sub =>
      obtain ⟨_,_,pick⟩ := ih sub
      rw [pushEnv] at pick
      exact ⟨_,_,.all (by rw [fr]; trivial) pick⟩

/-- One slot in the child comes from the indicated binder of the
    current written spine. -/
def LocalAt (d : Ty) (k : Nat) (u : Ty) (i : Nat) :=
  ∃ r, (wires d k)[r]? = some i ∧ UsesSlot u r

/-- The binder's variable remains free at this child, possibly after
    passing several domains. No private type argument is inspected. -/
inductive InScope (x : Site) : Ty → Nat → Prop where
  | fresh {k u r} : Domain x.ty k u → (wires x.ty k)[r]? = some x.pos →
      InScope x u r
  | pass {d k u r} : InScope x d r → Domain d k u →
      InScope x u (r+(wires d k).length)

theorem InScope.small {x d r} (h : InScope x d r) : sizeOf d < sizeOf x.ty := by
  induction h with
  | fresh e _ => exact e.small
  | pass _ e ih => exact Nat.lt_trans e.small ih

inductive Horizontal : Site → Site → Prop where
  | share {d k u i j} : Domain d k u → LocalAt d k u i → LocalAt d k u j →
      Horizontal ⟨d,i⟩ ⟨d,j⟩

theorem Horizontal.swap {x y} (h : Horizontal x y) : Horizontal y x := by
  cases h with | share d i j => exact .share d j i

/-- At the younger binder's spine a child mentions both its local
    variable and the older free variable. -/
inductive Vertical : Site → Site → Prop where
  | share {x d r k u j} : InScope x d r → Domain d k u →
      UsesSlot u (r+(wires d k).length) → LocalAt d k u j → Vertical x ⟨d,j⟩

theorem Vertical.small {x y} (h : Vertical x y) : sizeOf y.ty < sizeOf x.ty := by
  cases h with | share e _ _ _ => exact e.small

inductive Tall : Site → Nat → Prop where
  | one {x} : Binder x.ty x.pos → Tall x 1
  | same {x y n} : Horizontal x y → Tall y n → Tall x n
  | down {x y n} : Vertical x y → Tall y n → Tall x (n+1)

theorem Tall.bound {x n} (h : Tall x n) : 0 < n ∧ n ≤ sizeOf x.ty := by
  induction h with
  | @one y hy =>
    cases y with
    | mk d i =>
      cases d <;> simp <;> omega
  | same h _ ih => cases h; exact ih
  | down h _ ih => have := h.small; omega

inductive Within : Ty → Ty → Prop where
  | self {d} : Within d d
  | step {d k u v} : Domain d k u → Within v u → Within v d

theorem Within.le {u d} (e : Within u d) : sizeOf u ≤ sizeOf d := by
  induction e with
  | self => exact Nat.le_refl _
  | step h _ ih => exact Nat.le_trans ih (Nat.le_of_lt h.small)

/-- A group owns each child incident to one of its members. -/
inductive Owns : Site → Ty → Prop where
  | child {d k u i} : Domain d k u → LocalAt d k u i → Owns ⟨d,i⟩ u
  | same {x y u} : Horizontal x y → Owns y u → Owns x u

theorem Owns.small {x d} (h : Owns x d) : sizeOf d < sizeOf x.ty := by
  induction h with
  | child e _ => exact e.small
  | same e _ ih => cases e; exact ih

/-- Reverse words carry actual directed lengths. A maximal word is
    chosen only at the end of the argument. -/
inductive Written : Ty → Word → Prop where
  | empty {d} : Written d []
  | inside {u d w} : Within u d → Written u w → Written d w
  | single {x n} : Tall x n → Written x.ty [n]
  | join {x n u w} : Tall x n → Owns x u → Written u w → Written x.ty (w ++ [n])

theorem Written.bound {d w} (h : Written d w) :
    w.length ≤ sizeOf d ∧ ∀ i ∈ w, i ≤ sizeOf d := by
  induction h with
  | empty => simp
  | inside e _ ih => exact ⟨Nat.le_trans ih.1 e.le,fun i m => Nat.le_trans (ih.2 i m) e.le⟩
  | single h => have b := h.bound; simp; omega
  | join h e _ ih =>
    have b := h.bound
    have lt := e.small
    constructor
    · simp; omega
    · intro i m
      rcases List.mem_append.mp m with k|k
      · exact Nat.le_trans (ih.2 i k) (Nat.le_of_lt lt)
      · simp at k; subst i; exact b.2

def words (maxLetter : Nat) : Nat → List Word
  | 0 => [[]]
  | n+1 => [] :: (List.range (maxLetter+1)).flatMap fun i =>
      (words maxLetter n).map (i :: ·)

theorem boundedWords {m n w} (le : List.length w ≤ n) (h : ∀ i ∈ w, i ≤ m) :
    w ∈ words m n := by
  induction n generalizing w with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    subst w; exact List.mem_cons_self
  | succ n ih =>
    cases w with
    | nil => exact List.mem_cons_self
    | cons x l =>
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (Nat.lt_succ_of_le (h _ List.mem_cons_self)),?_⟩
      exact List.mem_map.mpr ⟨l,ih (Nat.le_of_succ_le_succ le) (fun i e =>
        h _ (List.mem_cons_of_mem _ e)),rfl⟩

theorem maximum (s : Ty) : ∃ w, Written s w ∧ ∀ a, Written s a → a ≤ w := by
  classical
  let l := (words (sizeOf s) (sizeOf s)).filter fun a => decide (Written s a)
  obtain ⟨w,m,hi⟩ := best [] l
  refine ⟨w,?_,?_⟩
  · rcases List.mem_cons.mp m with e|e
    · subst w; exact .empty
    · exact of_decide_eq_true (List.mem_filter.mp e).2
  · intro a h
    exact hi _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨boundedWords h.bound.1 h.bound.2,decide_eq_true h⟩))

open F17.CarrierAmplification F17.CarrierAmplification.Continuation F17.Stream

theorem grow {s w} (o : Ty.ok 0 s) (h : Written s w) : Written (Z s) (w ++ [1]) := by
  have eq : Z s = .all (.arr (.arr s (.var 0)) (.var 0)) := by
    simp [Z,liftClosed o,FiniteSpecialisation.Relative.a]
  rw [eq]
  refine .join (x:=⟨_,0⟩) (.one .first) (.child (.all .here) ?_) (.inside (.step .here .self) h)
  exact ⟨0,rfl,.inr rfl⟩

/-- A smaller sufficient implication stated directly over witnessed
    lengths, with no claim about a finite calculator. -/
def RouteGoal : Prop :=
  ∀ {s : Ty} {e d : Tm}, s.ok 0 →
    Both s [] (Z s) base base 0 1 0 1 [] (start (Z s) s e d) →
    ∀ w, Written s w → (∀ a, Written s a → a ≤ w) →
    Written (Z s) (w ++ [1]) → ∃ a, Written s a ∧ w ++ [1] ≤ a

theorem conclude (h : RouteGoal) {s : Ty} {c r : Tm}
    (o : s.ok 0) (hc : Has 0 [] c (.arr (Z s) s))
    (hr : Has 0 [] r (Interaction.recursion s (Z FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law s c r := by
  intro law
  have split := Continuation.split o hc hr law
  have tree := fromEquation o hc split.decode split.left
  obtain ⟨w,mem,top⟩ := maximum s
  obtain ⟨a,ok,le⟩ := h o tree w mem top (grow o mem)
  exact (List.le_trans le (top a ok)) (longer w 1)

#print axioms maximum
#print axioms grow
#print axioms conclude
end Cut17.Numbered.Shadow

````
