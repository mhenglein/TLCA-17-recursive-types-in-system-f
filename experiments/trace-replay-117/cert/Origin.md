# cert/Origin.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Replay
open F17 SamePass

namespace Cut17
/-- Only a slot free in the written type is an incidence. The
    expression supplied at that slot is intentionally absent. -/
def slotAt (d : Ty) (env : List Nat) (i : Nat) : Prop :=
  let rec seen : Ty → Nat → Prop
    | .var x, k => k ≤ x ∧ env[x-k]? = some i
    | .arr s t, k => seen s k ∨ seen t k
    | .all s, k => seen s (k+1)
  seen d 0

theorem older {d w n i} (lt : i ≠ n) (h : slotAt d (n::w) i) :
    slotAt (.all d) w i := by
  suffices p : ∀ a k, slotAt.seen (n::w) i a k → slotAt.seen w i a (k+1) from p d 0 h
  intro a
  induction a with
  | var x =>
    intro k a
    simp only [slotAt.seen] at *
    obtain ⟨l,e⟩ := a
    by_cases eq : x = k
    · simp [eq] at e; omega
    refine ⟨by omega,?_⟩
    rw [show x-k = (x-(k+1))+1 by omega] at e
    exact e
  | arr s t ih jh => exact fun k h => Or.imp (ih k) (jh k) h
  | all d ih => exact fun k => ih (k+1)

/-- Every leading argument gate in the result was already present as
    a pending argument, or was created at this opening. In the latter
    case all its earlier slots belong to the single entering gate. -/
theorem provenance {r clean d w n m s j k t}
    (op : Opens r clean d w n m s j k t) {a b e x}
    (hit : F.arg (.gate a b e x) ∈ t) :
    F.arg (.gate a b e x) ∈ s ∨
      (m ≤ a ∧ ∀ i < n, slotAt b e i → slotAt d w i) := by
  induction op with
  | stop h _ =>
    left
    cases h with
    | keep => exact hit
    | add => simpa using hit
    | cancel => exact List.mem_cons_of_mem _ hit
  | dom _ ih =>
    rcases List.mem_cons.mp hit with head | tl
    · cases head
      exact .inr ⟨Nat.le_refl _,fun _ _ h => .inl h⟩
    rcases ih tl with old | ⟨born,sub⟩
    · exact .inl (List.mem_cons_of_mem _ old)
    · exact .inr ⟨by omega,fun i l h => .inr (sub i l h)⟩
  | inst _ _ _ ih =>
    rcases List.mem_cons.mp hit with head | tl
    · cases head
    rcases ih tl with old | ⟨born,sub⟩
    · exact .inl (List.mem_cons_of_mem _ old)
    · exact .inr ⟨born,fun i l h => older (Nat.ne_of_lt l) (sub i (by omega) h)⟩
#print axioms provenance

/-- A gate with no incident retained slot may have either colour.
    Colouring a gate does not recursively recolour old gates inside. -/
structure Paint where
  bit : Nat → Bool
  gate : Nat → Bool
  keep : Nat

def uniform (p : Paint) (q : Bool) (d : Ty) (w : List Nat) :=
  ∀ i, p.keep ≤ i → slotAt d w i → p.bit i = q

def ok (p : Paint) : E Ty → Prop
  | .v _ => True
  | .lam b | .gen b | .inst b _ => ok p b
  | .app b x => ok p b ∧ ok p x
  | .gate m d w b => uniform p (p.gate m) d w ∧ ok p b

def stack (p : Paint) : Fs Ty → Prop
  | [] => True
  | .arg x :: s => ok p x ∧ stack p s
  | _ :: s => stack p s

theorem mapOK {p} (x : E Ty) (k : Nat) :
    ok p (SamePass.map raise k x) ↔ ok p x := by
  induction x generalizing k <;> simp_all [ok,SamePass.map]
theorem liftOK {p} (x : E Ty) (k : Nat) : ok p (lift k x) ↔ ok p x := by
  induction x generalizing k <;> simp_all [ok,lift]
theorem betaOK {p x b} (k : Nat) (u : ok p x) (v : ok p b) :
    ok p (term raise k x b) := by
  induction b generalizing k x with
  | v => simp only [term]; split <;> first | trivial | (split <;> first | assumption | trivial)
  | lam _ ih => exact ih _ ((liftOK _ _).mpr u) v
  | gen _ ih => exact ih _ ((mapOK _ _).mpr u) v
  | inst _ _ ih => exact ih _ u v
  | app _ _ ih jh => exact ⟨ih _ u v.1,jh _ u v.2⟩
  | gate _ _ _ _ ih => exact ⟨v.1,ih _ u v.2⟩
theorem typeOK {p} (b : E Ty) (k : Nat) (a : Ty) :
    ok p (typeSub raise Ty.put k a b) ↔ ok p b := by
  induction b generalizing k a <;> simp_all [ok,typeSub]

/-- Opening a gate allocates one contiguous block of fresh choices and
    one block of fresh gate numbers. All inherit the opening gate bit. -/
theorem inheritBit {r clean d w n m s j k t p q}
    (o : Opens r clean d w n m s j k t)
    (choices : ∀ i, n ≤ i → i < j → p.bit i = q)
    (gates : ∀ i, m ≤ i → i < k → p.gate i = q)
    (u : uniform p q d w) (h : stack p s) :
    n ≤ j ∧ m ≤ k ∧ stack p t := by
  induction o with
  | stop a _ => cases a <;> exact ⟨Nat.le_refl _,Nat.le_refl _,h⟩
  | @dom b d w n m s j k t x _ ih =>
    obtain ⟨l,g,st⟩ := ih choices (fun i a => gates i (by omega))
      (fun i a sub => u i a (.inr sub)) h.2
    refine ⟨l,by omega,⟨⟨?_,h.1⟩,st⟩⟩
    rw [gates m (by omega) g]
    exact fun i a sub => u i a (.inl sub)
  | @inst d w n m s j k t a b _ _ op ih =>
    have bounds : ∀ {d w n m s j k t}, Opens r clean d w n m s j k t → n ≤ j := by
      intro d w n m s j k t z
      induction z <;> omega
    have nj := bounds op
    refine ⟨by omega,(ih (fun i l => choices i (by omega)) gates ?_ h).2⟩
    intro i l hit
    by_cases e : i = n
    · exact choices i (by omega) (by omega)
    · exact u i l (older e hit)

#print axioms inheritBit

def agree (p : Paint) (s : C Ty) := ok p s.head ∧ stack p s.args
def assigns (p : Paint) (s t : C Ty) :=
  ∀ i d w b, s.head = .gate i d w b →
    (∀ x, s.choice ≤ x → x < t.choice → p.bit x = p.gate i) ∧
    (∀ x, s.birth ≤ x → x < t.birth → p.gate x = p.gate i)

theorem preserve {r clean s t p} (st : Step r clean s t)
    (colors : assigns p s t) (good : agree p s) : agree p t := by
  cases st with
  | app => exact ⟨good.1.1,good.1.2,good.2⟩
  | inst => exact good
  | beta => exact ⟨betaOK 0 good.2.1 good.1,good.2.2⟩
  | betaTy => exact ⟨(typeOK _ _ _).mpr good.1,good.2⟩
  | demand op =>
    obtain ⟨c,g⟩ := colors _ _ _ _ rfl
    exact ⟨good.1.2,(inheritBit op c g good.1.1 good.2).2.2⟩

def allocated (p : Paint) : List (C Ty) → Prop
  | a::b::l => assigns p a b ∧ allocated p (b::l)
  | _ => True

theorem allSteps {r clean s l p} (run : Run r clean s l)
    (colors : allocated p l) (good : agree p s) :
    ∀ x ∈ l, agree p x := by
  induction run with
  | done => simpa using good
  | @more s t l st rest ih =>
    have head : ∃ u, l = t::u := by cases rest <;> exact ⟨_,rfl⟩
    obtain ⟨u,rfl⟩ := head
    rw [allocated] at colors
    obtain ⟨c,g⟩ := colors
    intro x h
    rcases List.mem_cons.mp h with eq|mem
    · exact eq ▸ good
    · exact ih g (preserve st c good) x mem

#print axioms allSteps
end Cut17

````
