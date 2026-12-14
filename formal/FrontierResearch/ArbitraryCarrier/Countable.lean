import FrontierResearch.ArbitraryCarrier.Reader

/-! No countable list of strict upper bounds suffices. Iteration
alone gives a result about traces. Recursion pins down the whole
domain of a hidden choice on closed values. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal
open Tags (Can initial ap cb bot)
open Interaction (recursion)

variable {W : Policy} {n : Ty} {c r : Tm}

/-- The same constructor output is absent in both cases. -/
structure Trace (W : Policy) (n : Ty) (c : Tm) (xs : Nat → D) (q : Can) : Prop where
  allowed : W n q
  covers : ∀ i, q.holds (xs i)
  parentPasses : carrier W n (parent n c xs)
  omits : ¬ q.holds (parent n c xs)

theorem recursionTrace (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (RType n))
    (law : Algebra.Law n c r) {xs} (h : ∀ i, carrier W n (xs i)) :
    ∃ q, Trace W n c xs q ∧ inside W n q := by
  have hw := passesParent o a hc h
  have ok : (recursion n (P (.var 0))).ok 0 :=
    ⟨⟨⟨by simp [Ty.ok],Ty.up (Ty.up o _) _⟩,⟨⟨by simp [Ty.ok],by simp [Ty.ok]⟩,Pok (by simp [Ty.ok]),by simp [Ty.ok]⟩⟩,
      Ty.up o _,by simp [Ty.ok]⟩
  obtain ⟨q,cut,sub⟩ := recCut o law (a.typed ok hr) a.permit
    (readerClosed (fun i => (h i).1)) hw
  exact ⟨q,⟨cut.allowed,containsAll a cut,hw,cut.omits⟩,sub⟩

theorem iterationTrace (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (iterator n (P (.var 0))))
    (law : iterLaw n c r) {xs} (h : ∀ i, carrier W n (xs i)) :
    ∃ q, Trace W n c xs q := by
  have hw := passesParent o a hc h
  have ok : (iterator n (P (.var 0))).ok 0 :=
    ⟨⟨⟨by simp [Ty.ok],by simp [Ty.ok]⟩,Pok (by simp [Ty.ok]),by simp [Ty.ok]⟩,Ty.up o _,by simp [Ty.ok]⟩
  obtain ⟨q,cut⟩ := iterCut o law (a.typed ok hr) a.permit
    (readerClosed (fun i => (h i).1)) hw
  exact ⟨q,cut.allowed,containsAll a cut,hw,cut.omits⟩

def proper (W : Policy) (n : Ty) (q : Can) :=
  W n q ∧ ∃ w, carrier W n w ∧ ¬ q.holds w

/-- The bounds need not be permitted, or even contain bottom.
Only their intersections with the carrier matter. -/
def dominates (W : Policy) (n : Ty) (family : Can → Prop) (A : Nat → D → Prop) :=
  (∀ i, ∃ x, carrier W n x ∧ ¬ A i x) ∧
  ∀ q, proper W n q → family q → ∃ i, ∀ x, carrier W n x → q.holds x → A i x

theorem diagonal {A family} (h : dominates W n family A)
    (p : ∀ xs, (∀ i, carrier W n (xs i)) → ∃ q, Trace W n c xs q) :
    ∃ xs q, (∀ i, carrier W n (xs i) ∧ ¬ A i (xs i)) ∧ Trace W n c xs q ∧ ¬ family q := by
  obtain ⟨xs,hx⟩ := Classical.axiomOfChoice h.1
  obtain ⟨q,k⟩ := p xs (fun i => (hx i).1)
  refine ⟨xs,q,hx,k,?_⟩
  intro sub
  obtain ⟨i,b⟩ := h.2 q ⟨k.allowed,_,k.parentPasses,k.omits⟩ sub
  exact (hx i).2 (b _ (hx i).1 (k.covers i))

/-- Representation-independent conditional exclusion. -/
theorem noCountable (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (RType n))
    (law : Algebra.Law n c r) (A) : ¬ dominates W n (inside W n) A := by
  intro d
  obtain ⟨xs,hx⟩ := Classical.axiomOfChoice d.1
  obtain ⟨q,k,sub⟩ := recursionTrace o a hc hr law (xs := xs) (fun i => (hx i).1)
  obtain ⟨i,b⟩ := d.2 q ⟨k.allowed,_,k.parentPasses,k.omits⟩ sub
  exact (hx i).2 (b _ (hx i).1 (k.covers i))

/-- For iteration, under that same bound one gets a witness outside
the carrier instead of a contradiction. -/
theorem escapes (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (iterator n (P (.var 0))))
    (law : iterLaw n c r) {A} (h : dominates W n (inside W n) A) :
    ∃ xs q, (∀ i, carrier W n (xs i) ∧ ¬ A i (xs i)) ∧ Trace W n c xs q ∧ ¬ inside W n q :=
  diagonal h (fun _ => iterationTrace o a hc hr law)

/-- Even pure iteration forbids the analogous bound on all traces. -/
theorem noTraceBound (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (P n) n)) (hr : Has 0 [] r (iterator n (P (.var 0))))
    (law : iterLaw n c r) (A) : ¬ dominates W n (fun _ => True) A := by
  intro h
  obtain ⟨_,_,_,_,bad⟩ := diagonal h (fun _ => iterationTrace o a hc hr law)
  exact bad trivial

end F17.ArbitraryCarrier
