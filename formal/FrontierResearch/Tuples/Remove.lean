import FrontierResearch.Tuples.Events

namespace F17.Words
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)
noncomputable section


def without (q : Nat) : World := fun i => i ≠ q
def erase (q : Nat) (s : Word) := s.map (fun i => if i = q then 0 else i)

theorem eraseLe (q s) : below (erase q s) s := by
  induction s with
  | nil => exact trivial
  | cons i s ih =>
    refine ⟨?_,ih⟩
    by_cases e : i = q <;> simp [e]

theorem eraseMono (q) {s t} (e : below s t) : below (erase q s) (erase q t) := by
  induction s generalizing t with
  | nil => cases t <;> first | exact trivial | contradiction
  | cons i s ih =>
    cases t with
    | nil => contradiction
    | cons j t =>
      refine ⟨?_,ih e.2⟩
      rcases e.1 with rfl|rfl <;> simp

theorem erased {q} (ne : q ≠ 0) (s) : usable (without q) (erase q s) := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  unfold without; split <;> omega

theorem retained {q s} (e : ¬ event q s) : erase q s = s :=
  by
    induction s with
    | nil => rfl
    | cons i s ih =>
      have a : i ≠ q := fun z => e (by simp [event,z])
      have b : ¬ event q s := fun h => e (List.mem_cons_of_mem _ h)
      simp only [erase,List.map_cons,if_neg a]
      exact congrArg (List.cons i) (ih b)

theorem monoRead {p r : D} (e : subsetD p r) (s x) :
    subsetD (read s p x) (read s r x) := by
  induction s generalizing p r with
  | nil => exact e
  | cons i s ih =>
    apply ih (p := obs p i _) (r := obs r i _)
    rintro a ⟨us,⟨vs,h,m⟩,g⟩
    exact ⟨us,⟨vs,e _ h,m⟩,g⟩

theorem belowLength {s t} (e : below s t) : s.length = t.length := by
  induction s generalizing t with
  | nil => cases t <;> first | rfl | contradiction
  | cons i s ih =>
    cases t with
    | nil => contradiction
    | cons j t => exact congrArg Nat.succ (ih e.2)

theorem raised {p : D} (hp : Closed p) {s t} (e : below s t)
    (h : read s p empty .ground) : read t p empty .ground := by
  have a : subsetD (point (spike s)) p := fun _ m => hp m (force _ hp h)
  exact monoRead a t empty _ ((observe (belowLength e) ve).mpr e)

def low (q : Nat) (p : D) : Profile := fun s => read (erase q s) p empty .ground
theorem lowUp {q p} (hp : Closed p) : up (low q p) :=
  fun _ _ e => raised hp (eraseMono q e)
theorem lowBound {n q p} (hp : Closed p) : subsetD (rep n (low q p)) p :=
  contained hp (fun s _ h => raised hp (eraseLe q s) h)

variable {n q : Nat} {p k : Row}

theorem highChart (ne : q ≠ 0) (hp : good p) (r : inputs (without q) n answer p) (j) :
    chart n (joinD (p j) (rep n (event q))) (union (low q (p j)) (event q)) := by
  refine ⟨cj (hp j) (cr _ _),?_⟩
  intro s l x hx
  rw [readJoin]
  change flag (read s (p j) x .ground ∨ read s (rep n (event q)) x .ground) = _
  apply congrArg flag; apply propext
  rw [realize (eventUp ne) s l hx]
  by_cases e : event q s
  · exact ⟨fun _ => Or.inr e,fun _ => Or.inr e⟩
  · have u : usable (without q) s := fun _ m z => e (z ▸ m)
    have t := stable r l u j x hx
    have b : read s (p j) x .ground ↔ read s (p j) empty .ground := by
      exact (bitOne (p := read s (p j) x)).symm.trans ((iff_of_eq (congrArg (· = 1) t)).trans bitOne)
    unfold union low
    rw [retained e,b]

theorem lowerRow (ne : q ≠ 0) (hp : good p) (r : inputs (without q) n answer p) :
    inputs Tags.allTags n answer (fun j => rep n (low q (p j))) := by
  intro s l _ xs v
  let u := erase q s
  have b : balance (run p u (fun _ => empty)) :=
    r u (by simp [u,erase,l]) (erased ne s) _ (fun _ => ve)
  have e (j) : bit (read s (rep n (low q (p j))) (xs j)) = bit (read u (p j) empty) :=
    (canonical (lowUp (q := q) (hp j))).2 s l _ (v j)
  change balance (run _ _ _)
  simp only [balance,run,e]
  exact b

theorem squeeze (h : callbacks Tags.allTags n answer k) (ne : q ≠ 0)
    (m : score k .a (rep n (event q)) = score k .a bot)
    (hp : good p) (r : inputs (without q) n answer p) (j) :
    score k j (p j) = score k j (rep n (low q (p j))) := by
  have a := canonical (n := n) (lowUp (q := q) (hp j))
  have b := canonical (n := n) (eventUp ne)
  have c := canonical (n := n) (meetUp (lowUp (q := q) (hp j)) (eventUp ne))
  have d := highChart ne hp r j
  have z := modular h a b c d
  have l : score k .a bot ≤ score k .a (rep n (meet (low q (p j)) (event q))) :=
    monoArg (p := bot) (q := rep n _) (fun _ f => False.elim f) _
  have t := transfer h a a j
  have u := transfer h d d j
  have w : score k j (rep n (low q (p j))) ≤ score k j (p j) :=
    monoArg (lowBound (hp j)) _
  have y : score k j (p j) ≤ score k j (joinD (p j) (rep n (event q))) :=
    monoArg (p := p j) (q := joinD (p j) _) (fun _ f => Or.inl f) _
  omega

theorem remove (h : callbacks Tags.allTags n answer k) (ne : q ≠ 0)
    (m : score k .a (rep n (event q)) = score k .a bot) :
    callbacks (without q) n answer k := by
  intro p hp r
  have u := h _ (fun j => cr _ _) (lowerRow ne hp r)
  have e := squeeze h ne m hp r
  change score k .a (p .a) + score k .b (p .b) = score k .c (p .c) + score k .d (p .d)
  rw [e .a,e .b,e .c,e .d]
  exact u

end
end F17.Words
