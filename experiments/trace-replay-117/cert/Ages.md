# cert/Ages.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Shadow
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- A saved reception from before the suffix contains a complete
    earlier operand, recursively including any private compound. -/
def Aged (low keep : Nat) : A → Prop
  | .idx _ | .ext _ => True
  | .arr a b => Aged low keep a ∧ Aged low keep b
  | .all b => Aged low keep b
  | .rx i a => (i < keep → Before low a) ∧ Aged low keep a

theorem bornEarly {j a} (h : Before j a) (keep : Nat) : Aged j keep a := by
  induction a with
  | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ ih => exact ih h
  | rx _ _ ih => exact ⟨fun _ => h,ih h⟩
  | _ => trivial

theorem later {i j a} (le : i ≤ j) (h : Before i a) : Before j a := by
  induction a with
  | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ ih | rx _ _ ih => exact ih h
  | ext => exact Nat.lt_of_lt_of_le h le
  | idx => trivial

/-- One invariant supports two applications. Before bounds all names
    up to a cut. Aged then freezes the ages of the earlier operands. -/
structure Policy (P : A → Prop) (keep : Nat) where
  idx : ∀ i, P (.idx i)
  arr : ∀ a b, P a → P b → P (.arr a b)
  all : ∀ b, P b → P (.all b)
  rx : ∀ i a, keep ≤ i → P a → P (.rx i a)

def En (P : A → Prop) (s : Env) := ∀ i, P (s i)
def Timely (P : A → Prop) : V → Prop
  | .ref .. => True
  | .code _ s e => En P s ∧ ∀ i, Timely P (e i)
  | .gate _ s t x => En P s ∧ En P t ∧ Timely P x

def PendingTime (P : A → Prop) : Fs → Prop
  | [] => True
  | .arg x::l => Timely P x ∧ PendingTime P l
  | .inst a::l => P a ∧ PendingTime P l
  | _::l => PendingTime P l

variable {P Q : A → Prop} {keep : Nat}

theorem enlarge {x} (h : Timely P x) (e : ∀ a, P a → Q a) : Timely Q x := by
  induction x with
  | ref => trivial
  | code _ _ _ ih => exact ⟨fun i => e _ (h.1 i),fun i => ih i (h.2 i)⟩
  | gate _ _ _ _ ih => exact ⟨fun i => e _ (h.1 i),fun i => e _ (h.2.1 i),ih h.2.2⟩

theorem extendEnv {s a} (env : En P s) (e : P a) : En P (add s a) := by
  rintro (_|i)
  · exact e
  · exact env i

theorem typedRead {s} (p : Policy P keep) (env : En P s) (k d) : P (FirstPass.read s k d) := by
  induction d generalizing k with
  | var => simp only [FirstPass.read]; split; exact p.idx _; exact env _
  | arr _ _ ih jh => exact p.arr _ _ (ih k) (jh k)
  | all _ ih => exact p.all _ (ih _)

theorem timedStep {v l x u} (p : Policy P keep) (mv : Local v l x u)
    (a : Timely P v) (b : PendingTime P l) : Timely P x ∧ PendingTime P u := by
  cases mv with
  | fetch => exact ⟨a.2 _,b⟩
  | app => exact ⟨a,a,b⟩
  | lam =>
    refine ⟨⟨a.1,?_⟩,b.2⟩
    rintro (_|i)
    · exact b.1
    · exact a.2 i
  | inst => exact ⟨a,typedRead p a.1 0 _,b⟩
  | gen => exact ⟨⟨extendEnv a.1 b.1,a.2⟩,b.2⟩

theorem timedTurn {a b l u} (e : Turn a b l u) (h : PendingTime P l) :
    PendingTime P u := by cases e <;> exact h

theorem timedJump {d s t n l j u} (p : Policy P keep) (jp : Jump d s t n l j u)
    (le : keep ≤ n) (a : En P s) (b : En P t) (h : PendingTime P l) :
    keep ≤ j ∧ PendingTime P u := by
  induction jp with
  | done e => exact ⟨le,timedTurn e h⟩
  | arr _ ih =>
    obtain ⟨next,rest⟩ := ih le a b h.2
    exact ⟨next,⟨b,a,h.1⟩,rest⟩
  | all _ ih =>
    have new := p.rx _ _ le h.1
    obtain ⟨next,rest⟩ := ih (by omega) (extendEnv a new) (extendEnv b h.1) h.2
    exact ⟨next,new,rest⟩

theorem timed {v l n j x u} (p : Policy P keep) (r : Exec v l n j x u)
    (le : keep ≤ n) (a : Timely P v) (b : PendingTime P l) :
    keep ≤ j ∧ Timely P x ∧ PendingTime P u := by
  induction r with
  | done => exact ⟨le,a,b⟩
  | step _ mv _ ih =>
    obtain ⟨head,stack⟩ := timedStep p mv a b
    exact ih le head stack
  | gate _ jp _ ih =>
    obtain ⟨next,stack⟩ := timedJump p jp le a.1 a.2.1 b
    exact ih next a.2.2 stack

theorem beforePolicy (j : Nat) : Policy (Before j) 0 :=
  ⟨fun _ => trivial,fun _ _ a b => ⟨a,b⟩,fun _ a => a,fun _ _ _ a => a⟩

theorem agePolicy (low keep : Nat) : Policy (Aged low keep) keep :=
  ⟨fun _ => trivial,fun _ _ a b => ⟨a,b⟩,fun _ a => a,fun _ _ l a =>
    ⟨fun e => False.elim (Nat.not_lt_of_ge l e),a⟩⟩

theorem guardOf {low v} {a : D v} (h : Timely (Aged low keep) v) : Guard low keep a := by
  induction a with
  | ref => trivial
  | code _ ih => exact fun i => ih _ (h.2 i)
  | @gate d s t x g al sub ih =>
    refine ⟨?_,ih h.2.2⟩
    intro i r ix lt
    have pair := al i
    rw [ix] at pair
    rcases pair with e|e
    · have old := h.1 i
      rw [e] at old ⊢
      exact ⟨old.1 lt,old.1 lt⟩
    · have old := h.2.1 i
      rw [e] at old ⊢
      exact ⟨old.1 lt,old.1 lt⟩

theorem probesTime {s j d} (h : ∀ k, j ≤ k → k < j + width d → P (.ext k)) :
    PendingTime P (enter s j d) := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih =>
    simp only [width] at h
    exact ⟨trivial,ih (fun k e f => h _ (by omega) (by omega))⟩
  | all _ ih =>
    simp only [width] at h
    exact ⟨h j (by omega) (by omega),ih (fun k e f => h _ (by omega) (by omega))⟩

theorem selectedTime {l x k} {b : Deck l} {a : D x}
    (h : PendingTime P l) (sel : Selected b k a) : Timely P x := by
  induction sel with
  | here => exact h.1
  | arg _ ih | inst _ ih => exact ih h.2
  | _ _ ih => exact ih h

/-- The admissible suffix starts are pairs of actual external-name
    and reception counters at entries to passes on the branch. -/
abbrev Starts := List (Nat × Nat)

def Covers (v : V) (j n : Nat) (starts : Starts) :=
  Timely (Before j) v ∧ ∀ low keep, (low,keep) ∈ starts →
    keep ≤ n ∧ Timely (Aged low keep) v

theorem addHere {v j n starts} (h : Covers v j n starts) : Covers v j n ((j,n)::starts) := by
  refine ⟨h.1,?_⟩
  intro low keep mem
  rcases List.mem_cons.mp mem with e|mem
  · cases e; exact ⟨Nat.le_refl _,enlarge h.1 (fun _ b => bornEarly b _)⟩
  · exact h.2 _ _ mem

theorem coversRoot (u v e d) : Covers (root u v e d) 1 0 [] := by
  have baseOK : En (Before 1) base := fun _ => Nat.zero_lt_succ _
  have cl (t : Tm) : Timely (Before 1) (close t) := ⟨baseOK,fun _ => trivial⟩
  refine ⟨⟨baseOK,?_⟩,by simp⟩
  rintro (_|i)
  · refine ⟨baseOK,baseOK,baseOK,?_⟩
    rintro (_|i)
    · trivial
    · exact cl _
  · exact cl _

theorem coverChild {v s d j n k z l x u starts} {deck : Deck l} {a : D x}
    (h : Covers v j n starts) (r : Exec v (enter s j d) n k z l) (sel : Selected deck u a) :
    Covers x (j+width d) k ((j,n)::starts) := by
  have early := enlarge h.1 (fun _ => later (Nat.le_add_right j (width d)))
  have st := timed (beforePolicy _) r (Nat.zero_le _) early (probesTime (fun _ _ lt => lt))
  refine ⟨selectedTime st.2.2 sel,?_⟩
  intro low keep mem
  obtain ⟨le,sub⟩ := (addHere h).2 low keep mem
  have old := timed (agePolicy _ _) r le sub (probesTime (fun _ _ _ => trivial))
  exact ⟨old.1,selectedTime old.2.2 sel⟩

def OlderRule (t d : Ty) (s r : Env) (past : List Event) (starts : Starts) : Prop :=
  ∀ low keep, (low,keep) ∈ starts → ∀ b, ClosedBits t past keep b →
    ∃ q, Coherent s r d low (cutInk t past keep b) q

theorem earlier {t d s r v i j n m past starts} {seed : D v}
    (ps : Passes t d s r i j n m past seed) (cov : Covers v j n starts) :
    OlderRule t d s r past starts := by
  intro low keep mem b bits
  have f : Forest t n m past := by cases ps; assumption
  exact suffix ps (cutValid f bits) (guardOf (cov.2 _ _ mem).2)

#print axioms guardOf
#print axioms coverChild
#print axioms earlier
end Cut17.Numbered.Shadow

````
