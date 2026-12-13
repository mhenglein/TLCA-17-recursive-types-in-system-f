import FrontierResearch.Fibre.Encode

namespace F17.Fibre
open Pure.Model Square
open Tags (bot cp)

namespace Window
variable {t : Ty} (w : Window t)

def seq (c : Tm) : Nat → D
  | 0 => w.code c 1 hi
  | j+1 => w.code c 0 (seq c j)

theorem valid (c j) : Closed (w.seq c j) := by
  induction j with
  | zero => exact w.codeClosed _ _ (cp _)
  | succ _ ih => exact w.codeClosed _ _ ih

theorem diagSeq {k c} (h : Has k [] c (.arr (P t) t)) (j) :
    w.R (w.seq c j) (w.seq c j) := by
  induction j with
  | zero => exact w.self h _ (cp _) w.high
  | succ _ ih => exact w.self h _ (w.valid _ _) ih

theorem separate {k c d} (h : Embeds k (P t) t c d) {i j} (e : i < j) :
    ¬ w.R (w.seq c i) (w.seq c j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact w.diff (w.reflect h (n := 1) (m := 0) (cp .ground) (w.valid c j) r 2
        (by unfold three; decide))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro r
      exact ih (Nat.lt_of_succ_lt_succ e)
        (w.reflect h (n := 0) (m := 0) (w.valid c i) (w.valid c j) r 1
          (by unfold three; decide))

include w in
theorem exclude {k c d} (h : Embeds k (P t) t c d) : False := by
  obtain ⟨i,j,e,a⟩ := repeatRow w.rows (w.seq c)
  apply w.separate h e
  rw [a]
  exact w.diagSeq h.code j

end Window

theorem bodyBound {n t c d} (p : Body t) : ¬ Embeds n (P t) t c d := by
  obtain ⟨w⟩ := p.plain
  exact w.exclude

theorem allBound {n t c d} (p : Body t) (r : Returning.endsAt 0 t = true) :
    ¬ Embeds n (P (.all t)) (.all t) c d := by
  obtain ⟨w⟩ := p.masked r
  exact w.exclude

/-- Test the same construction on the two higher-order cases. -/
def callback (u : Ty) := Ty.all (.arr (.arr (P u) (.var 0)) (.var 0))
def inner := Ty.arr (.arr (.var 0) (.var 0)) (.var 0)

theorem callbackBound {n t c d} (p : Body t) :
    ¬ Embeds n (P (callback t)) (callback t) c d :=
  allBound (.arr (.arr (.poly p) (.var 0)) (.var 0)) rfl

end F17.Fibre
