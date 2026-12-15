# cert/Endpoint.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Written
open F17 FirstPass
namespace Cut17.Numbered.Shadow

def BindsBefore (n : Nat) (a : A) := ∀ i ∈ route a, i < n

theorem unchangedCount {a n p u m} (keep : Retain n m p u) (bound : BindsBefore n a) :
    flips u a = flips p a := by
  rw [counted,counted]
  generalize e : route a = w
  unfold BindsBefore at bound
  rw [e] at bound
  clear e
  induction w with
  | nil => rfl
  | cons i w ih =>
    have low := keep.1 i (bound i List.mem_cons_self)
    have step := ih (fun x h => bound _ (List.mem_cons_of_mem _ h))
    change (u.bit i ^^ sumBits u.bit w) = (p.bit i ^^ sumBits p.bit w)
    rw [step,low]

theorem usedUnder {d i} (h : UsesSlot (.all d) i) : UsesSlot d (i+1) := by
  suffices f : ∀ a k, UsesSlot.go i a (k+1) → UsesSlot.go (i+1) a k from f d 0 h
  intro a
  induction a with
  | var j => intro k h; simp only [UsesSlot.go] at *; omega
  | arr _ _ ih jh => exact fun k e => Or.imp (ih k) (jh k) e
  | all _ ih => exact fun k => ih (k+1)

/-- A terminal comparison and the comparisons on all selected
    arguments exhaust the free slots of the written type. -/
theorem slotsOf {P : A → A → Prop} {d s t p j c l z}
    (walk : Transfers p c d j t l z)
    (term : P (tip s j d) z)
    (args : ∀ k u g x, Pick (showEnv t) d (drop l) k u g x →
      ∀ i, UsesSlot u i → P (through s (enter s j d) k i) (through t l k i)) :
    ∀ i, UsesSlot d i → P (s i) (t i) := by
  induction walk generalizing s with
  | @terminal i j s l a nil eq =>
    intro x used
    change i = x+0 at used
    subst a
    subst i
    exact term
  | arg _ ih =>
    intro i used
    rcases used with left|right
    · exact args _ _ _ _ .here i left
    · exact ih term (fun k u g x h => args _ _ _ _ (.later h)) _ right
  | @inst d j t a l z fullA parity sub ih =>
    intro i used
    apply ih (s:=add s (.ext j)) term _ _ (usedUnder used)
    intro k u g x pick
    rw [pushEnv] at pick
    exact args _ _ _ _ (.all (by rw [fullA];trivial) pick)

def Endpoint (p : Ink) (c : Bool) (n : Nat) (x y : A) :=
  BindsBefore n x → BindsBefore n y → (flips p x ^^ flips p y) = c

/-- Full prefix. One change C on the actual numbered head gives
    both every new transfer parity and the old free-slot parity.
    The relation R observes that very head with side q xor C. -/
theorem simultaneous {t starts d s a v i j n m past p q R} {seed : D v}
    (tree : Both t starts d s a i j n m past seed)
    (col : Coloured t past 0 p) (side : Side p (Old j) (Earlier j R) seed q)
    (fuel : Nat) (size : sizeOf d < fuel) :
    ∃ k h hist l occ, ∃ deck : Deck l,
      Run (z:=.ref i (at0 a d)) n m past k h hist seed (entry s j d) (.ref occ) deck ∧
      ∃ ink, Retain n m p ink ∧ Coloured t hist 0 ink ∧ Since ink past hist ∧
      let c := change ink past hist
      R i occ (q ^^ c) ∧ (∃ z, Transfers ink c d j a l z) ∧
      ∀ u, UsesSlot d u → Endpoint p c n (s u) (a u) := by
  induction fuel generalizing t starts d s a v i j n m past p q R with
  | zero => omega
  | succ fuel ih =>
    cases tree with
    | head _ _ _ _ _ _ _ _ _ _ run _ _ _ data _ kids =>
      obtain ⟨ink,keep,col',since,ref,⟨z,walk,tipEq⟩,sub⟩ := data p q R col side
      refine ⟨_,_,_,_,_,_,run,ink,keep,col',since,ref,⟨z,walk⟩,?_⟩
      apply slotsOf (P:=Endpoint p _ n) walk
      · intro left right
        rw [← unchangedCount keep left,← unchangedCount keep right,Bool.xor_comm]
        exact tipEq
      · intro k u g w pick
        have small := Tied.smaller pick
        cases kids _ _ _ _ pick with
        | atSlot sel child =>
          obtain ⟨_,_,hist',_,_,_,_,ink',_,_,_,answer,_,ends⟩ :=
            ih child col' (sub pick sel).2 (by omega)
          have eq := answer rfl
          have swapBits : ∀ x a b : Bool, ((x ^^ a) ^^ b) = x → a = b := by
            intro x a b; cases x <;> cases a <;> cases b <;> decide
          have same := swapBits _ _ _ eq
          intro r used left right
          have le := (history run).1
          have p1 := ends r used (fun x h => Nat.lt_of_lt_of_le (right x h) le)
            (fun x h => Nat.lt_of_lt_of_le (left x h) le)
          rw [unchangedCount keep right,unchangedCount keep left,← same,Bool.xor_comm] at p1
          exact p1

def PriorSlots (n : Nat) (s t : Env) := ∀ i, BindsBefore n (s i) ∧ BindsBefore n (t i)
theorem baseSlots : PriorSlots 0 base base := by
  intro i
  simp [BindsBefore,base,route]

/-- The bound needed at all later cuts is automatic on actual selections. -/
theorem childSlots {s t d j l z n k u g x h}
    (old : PriorSlots n s t) (le : n ≤ h)
    (walk : Transfers allOn true d j t l z) (pick : Pick (showEnv t) d (drop l) k u g x)
    (times : OnStack (InPass j n h) l) :
    PriorSlots h (through t l k) (through s (enter s j d) k) := by
  intro r
  by_cases small : r < (wires d k).length
  · obtain ⟨_,a,atA,fresh,left,right⟩ := projected walk pick (List.getElem?_eq_getElem small) s
    rw [left,right]
    have range := pendingAt times atA _ (by omega) fresh
    exact ⟨fun i e => (countedRange range e).2,by simp [BindsBefore,route]⟩
  · obtain ⟨i,eq⟩ : ∃ i, r = i+(wires d k).length := ⟨r-(wires d k).length,by omega⟩
    subst r
    obtain ⟨a,b⟩ := retained (r:=i) walk pick s
    rw [a,b]
    exact ⟨fun y mem => Nat.lt_of_lt_of_le ((old i).2 y mem) le,
      fun y mem => Nat.lt_of_lt_of_le ((old i).1 y mem) le⟩

/-- A specific old occurrence with odd difference forces true
    parity at every written universal in this comparison. -/
theorem forced {t starts d s a v i j n m past p r} {seed : D v}
    (tree : Both t starts d s a i j n m past seed) (old : PriorSlots n s a)
    (col : Coloured t past 0 p) (used : UsesSlot d r)
    (odd : (flips p (s r) ^^ flips p (a r)) = true) :
    ∃ k h hist l occ, ∃ deck : Deck l,
      Run (z:=.ref i (at0 a d)) n m past k h hist seed (entry s j d) (.ref occ) deck ∧
      ∃ ink, Retain n m p ink ∧ Coloured t hist 0 ink ∧ Since ink past hist ∧
      change ink past hist = true ∧ ∃ z, Transfers ink true d j a l z := by
  have fresh : Early seed j := by cases tree; assumption
  obtain ⟨k,h,hist,l,occ,deck,run,ink,stay,ok,events,_,⟨z,walk⟩,slots⟩ :=
    simultaneous tree col (fresh _ false) (sizeOf d+1) (Nat.lt_succ_self _)
  have eq := slots r used (old r).1 (old r).2
  rw [odd] at eq
  rw [← eq] at walk
  exact ⟨k,h,hist,l,occ,deck,run,ink,stay,ok,events,eq.symm,z,walk⟩

#print axioms simultaneous
#print axioms childSlots
#print axioms forced
end Cut17.Numbered.Shadow

````
