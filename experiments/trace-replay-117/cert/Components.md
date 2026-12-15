# cert/Components.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Routes
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- Equality under all two-colourings constant on the written edges.
    Component indicators themselves satisfy the same edge equations. -/
def Connected (t : Ty) (hist : List Event) (keep i j : Nat) :=
  ∀ b, ClosedBits t hist keep b → b i = b j

noncomputable def part (t : Ty) (hist : List Event) (keep i j : Nat) : Bool := by
  classical
  exact decide (Connected t hist keep i j)

variable {t : Ty} {hist : List Event} {keep i j k : Nat} {b : Nat → Bool}

theorem part_on : part t hist keep i j = true ↔ Connected t hist keep i j := by
  classical
  simp [part]

theorem diagonal : part t hist keep i i = true := part_on.mpr (fun _ _ => rfl)

theorem sameBits (h : Connected t hist keep i j) :
    part t hist keep i = part t hist keep j := by
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [part_on,part_on]
  exact ⟨fun a b c => (h b c).symm.trans (a b c),fun a b c => (h b c).trans (a b c)⟩

theorem closedPart (t hist keep i) : ClosedBits t hist keep (part t hist keep i) := by
  intro d g gate x y lx ly a b
  apply Bool.eq_iff_iff.mpr
  rw [part_on,part_on]
  exact ⟨fun h p c => (h p c).trans (c _ _ gate _ _ lx ly a b),
    fun h p c => (h p c).trans (c _ _ gate _ _ ly lx b a)⟩

theorem constBits (c : Bool) : ClosedBits t hist keep (fun _ => c) := fun _ _ _ _ _ _ _ _ _ => rfl

theorem sum_add (p q : Nat → Bool) (w : List Nat) :
    sumBits (fun i => p i ^^ q i) w = (sumBits p w ^^ sumBits q w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change ((p i ^^ q i) ^^ sumBits (fun j => p j ^^ q j) w) =
      ((p i ^^ sumBits p w) ^^ (q i ^^ sumBits q w))
    rw [ih]
    cases p i <;> cases q i <;> cases sumBits p w <;> cases sumBits q w <;> rfl

/-- Remove one entire even component if its tested bit is one.
    Induction on the tail then finds an odd component disjoint from it. -/
theorem findPart {w} (valid : ClosedBits t hist keep b) (odd : sumBits b w = true) :
    ∃ i ∈ w, b i = true ∧ sumBits (part t hist keep i) w = true := by
  induction w generalizing b with
  | nil => cases odd
  | cons x w ih =>
    cases hit : b x with
    | false =>
      change (b x ^^ sumBits b w) = true at odd
      rw [hit,Bool.false_xor] at odd
      obtain ⟨i,mem,on,eq⟩ := ih valid odd
      have no : part t hist keep i x = false := by
        cases h : part t hist keep i x with
        | false => rfl
        | true => have z := part_on.mp h b valid; simp [hit,on] at z
      exact ⟨i,List.mem_cons_of_mem _ mem,on,by simpa [sumBits,no] using eq⟩
    | true =>
      cases he : sumBits (part t hist keep x) (x::w) with
      | true => exact ⟨x,List.mem_cons_self,hit,he⟩
      | false =>
        let f := fun i => b i ^^ part t hist keep x i
        have v : ClosedBits t hist keep f := by
          intro d g born i j a z l r
          simp only [f,valid _ _ born _ _ a z l r,closedPart t hist keep x _ _ born _ _ a z l r]
        have test : sumBits f (x::w) = true := by
          unfold f
          rw [sum_add,odd,he]; rfl
        have zero : f x = false := by simp [f,hit,diagonal]
        change (f x ^^ sumBits f w) = true at test
        rw [zero,Bool.false_xor] at test
        obtain ⟨i,mem,on,eq⟩ := ih v test
        have no : part t hist keep i x = false := by
          cases h : part t hist keep i x with
          | false => rfl
          | true => have z := part_on.mp h f v; simp [zero,on] at z
        have off : part t hist keep x i = false := by
          cases h : part t hist keep x i with
          | false => rfl
          | true => have z := sameBits (part_on.mp h); rw [← z,diagonal] at no; cases no
        simp only [f,off,Bool.xor_false] at on
        exact ⟨i,List.mem_cons_of_mem _ mem,on,by simpa [sumBits,no] using eq⟩

theorem closedColour {p} (h : Coloured t hist keep p) : ClosedBits t hist keep p.bit :=
  fun d g born x y lx ly a b => (h d g born x lx a).trans (h d g born y ly b).symm

theorem projectOld {prior} (sub : ∀ d g, Born t prior d g → Born t hist d g)
    (h : ClosedBits t hist keep b) : ClosedBits t prior keep b :=
  fun a g old => h _ _ (sub a g old)

theorem narrow {early} (le : early ≤ keep) (h : ClosedBits t hist early b) :
    ClosedBits t hist keep b :=
  fun d g born i j x y => h d g born i j (Nat.le_trans le x) (Nat.le_trans le y)

theorem splitPart {early} (le : early ≤ keep) (h : Connected t hist keep i j) :
    Connected t hist early i j := fun _ c => h _ (narrow le c)

theorem agedBorn {prior more a g} (e : hist = more ++ prior) (h : Born t prior a g) :
    Born t hist a g := by
  subst hist
  induction more with
  | nil => exact h
  | cons _ _ ih => exact .prior ih

/-- Edges added anywhere in this pass, even through a copied old
    gate, do not identify two previously distinct retained components. -/
theorem noJoin {v l n m past x f j k} {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a z c e)
    (h : Forest t n m past) (head : Track (Born t past) a) (args : All (Born t past) z)
    {u w} (lt : u < n) (lw : w < n) :
    Connected t hist keep u w ↔ Connected t past keep u w := by
  constructor
  · intro later b old
    obtain ⟨p,stay,col,_⟩ := propagate r h head args (cutValid h old)
    have eq := later _ (closedColour col)
    rw [stay.1 _ lt,stay.1 _ lw] at eq
    exact eq
  · intro earlier b new
    obtain ⟨_,eq⟩ := (history r).2.2
    exact earlier b (projectOld (fun _ _ => agedBorn eq) new)

theorem countedRange {a b w} (range : RangeList a b w) (mem : i ∈ w) :
    a ≤ i ∧ i < b := by
  induction w generalizing b with
  | nil => cases mem
  | cons x w ih =>
    obtain ⟨le,lt,tail⟩ := range
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨le,lt⟩
    · have := ih tail m; omega

/-- If a pass path had odd count in one component before shortening,
    a whole part of that component still counts oddly afterwards.
    Its witness lies in the counted pass. -/
theorem refineOdd {early w lo hi} (le : early ≤ keep) (range : RangeList lo hi w)
    (odd : sumBits (part t hist early i) w = true) :
    ∃ j, lo ≤ j ∧ j < hi ∧ Connected t hist early i j ∧
      sumBits (part t hist keep j) w = true ∧
      ∀ k, Connected t hist keep j k → Connected t hist early i k := by
  obtain ⟨j,mem,on,eq⟩ := findPart (narrow le (closedPart t hist early i)) odd
  obtain ⟨gt,lt⟩ := countedRange range mem
  have sub := part_on.mp on
  exact ⟨j,gt,lt,sub,eq,fun k edge b h => (sub b h).trans (splitPart le edge b h)⟩

/-- The first choice number of the demand that introduced x.
    Empty demands introduce no vertices. -/
def stamp : List Event → Nat → Nat
  | [], x => x
  | e::es, x => if x < e.start then stamp es x else e.start

theorem stampLe (hist x) : stamp hist x ≤ x := by
  induction hist with
  | nil => exact Nat.le_refl _
  | cons e l ih => simp only [stamp]; split <;> omega

theorem stampMono (hist) {i j} (le : i ≤ j) : stamp hist i ≤ stamp hist j := by
  induction hist with
  | nil => exact le
  | cons e l ih =>
    have := stampLe l i
    simp only [stamp]; split <;> split <;> omega

def Edge (t : Ty) (hist : List Event) (x y : Nat) :=
  ∃ d g, Born t hist d g ∧ slotAt d g.slots x ∧ slotAt d g.slots y

theorem Edge.swap (h : Edge t hist i j) : Edge t hist j i := by
  obtain ⟨d,g,w,l,r⟩ := h
  exact ⟨d,g,w,r,l⟩

theorem Edge.connected (h : Edge t hist i j) (le : keep ≤ i) (ge : keep ≤ j) :
    Connected t hist keep i j := by
  obtain ⟨d,g,w,l,r⟩ := h
  exact fun _ b => b _ _ w _ _ le ge l r

theorem Edge.shrink {e : Event} (gate : Born t hist e.written e.tag)
    (h : Edge t (e::hist) i j) (l : i < e.start) (r : j < e.start) : Edge t hist i j := by
  obtain ⟨d,g,w,a,b⟩ := h
  cases w with
  | prior w => exact ⟨_,_,w,a,b⟩
  | fresh w => exact ⟨_,_,gate,olderSlot w l a,olderSlot w r b⟩

theorem Edge.enter {e : Event} (f : Forest t e.start e.first hist)
    (h : Edge t (e::hist) i j) (l : i < e.start) (r : e.start ≤ j) :
    slotAt e.written e.tag.slots i := by
  obtain ⟨d,g,w,a,b⟩ := h
  cases w with
  | prior w => have := atBound (scope f w).2.1 b; omega
  | fresh w => exact olderSlot w l a

/-- Two older neighbours of the same demand are already adjacent,
    even when their incident new slots occur in different children. -/
theorem clique {n m x a y b} (f : Forest t n m hist)
    (p : Edge t hist x a) (q : Edge t hist y b)
    (early : stamp hist x < stamp hist a) (earlier : stamp hist y < stamp hist b)
    (same : stamp hist a = stamp hist b) : Edge t hist x y := by
  induction f with
  | base scopedTy =>
    obtain ⟨_,g,w,e,_⟩ := p
    cases w
    have := atBound (scope (Forest.base scopedTy) Born.root).2.1 e
    omega
  | @add n m past j k g d s u l v z r f born op ih =>
    by_cases low : a < n
    · have sa := stampLe past a
      have sx := stampLe past x
      have sb := stampLe past b
      have sy := stampLe past y
      simp only [stamp] at early earlier same
      have small : x < n ∧ b < n ∧ y < n := by
        by_cases ax : x < n <;> by_cases ab : b < n <;> by_cases ay : y < n <;>
          simp only [ax,ab,ay,low,if_true,if_false] at early earlier same <;> omega
      simp only [if_pos low,if_pos small.1,if_pos small.2.1,if_pos small.2.2] at early earlier same
      obtain ⟨_,_,w,l,r⟩ := ih (p.shrink born small.1 low) (q.shrink born small.2.2 small.2.1)
        early earlier same
      exact ⟨_,_,.prior w,l,r⟩
    · have ha : n ≤ a := by omega
      have sb := stampLe past b
      simp only [stamp] at early earlier same
      have small : x < n ∧ n ≤ b ∧ y < n := by
        by_cases ax : x < n <;> by_cases ab : b < n <;> by_cases ay : y < n <;>
          simp only [ax,ab,ay,low,if_true,if_false] at early earlier same <;> omega
      exact ⟨d,g,.prior born,p.enter f small.1 ha,q.enter f small.2.2 small.2.1⟩

inductive Forward (t : Ty) (hist : List Event) (keep root : Nat) : Nat → Prop where
  | refl : Forward t hist keep root root
  | step {i j : Nat} : Forward t hist keep root i → keep ≤ j → Edge t hist i j →
      stamp hist i ≤ stamp hist j → Forward t hist keep root j

theorem Forward.retained (h : Forward t hist keep i j) (a : keep ≤ i) : keep ≤ j := by
  cases h with
  | refl => exact a
  | step _ le _ _ => exact le

theorem Forward.component (h : Forward t hist keep i j) (a : keep ≤ i) : Connected t hist keep i j := by
  induction h with
  | refl => exact fun _ _ => rfl
  | step p b e _ ih =>
    exact fun _ c => (ih _ c).trans (e.connected (p.retained a) b _ c)

def First (t : Ty) (hist : List Event) (keep root : Nat) :=
  keep ≤ root ∧ ∀ x, keep ≤ x → Connected t hist keep root x → stamp hist root ≤ stamp hist x

/-- Induct on the forward path. At a strict step all earlier
    neighbours of the new demand meet the same old clique.
    This includes neighbours met via another local group. -/
theorem predecessors {n m root x} (f : Forest t n m hist) (first : First t hist keep root)
    (path : Forward t hist keep root x) {y z} (alive : keep ≤ y)
    (edge : Edge t hist y z) (earlier : stamp hist y < stamp hist z)
    (same : stamp hist x = stamp hist z) (member : Connected t hist keep root y) :
    Forward t hist keep root y := by
  induction path generalizing z with
  | refl =>
    have := first.2 _ alive member
    omega
  | @step a b walk ge arc le ih =>
    by_cases strict : stamp hist a < stamp hist b
    · have old := clique f arc edge strict earlier same
      by_cases precedes : stamp hist a ≤ stamp hist y
      · exact .step walk alive old precedes
      · exact ih old.swap (by omega) rfl
    · exact ih edge earlier (by omega)

theorem directed {n m root x} (f : Forest t n m hist) (first : First t hist keep root)
    (member : Connected t hist keep root x) : Forward t hist keep root x := by
  classical
  let colour := fun i => decide (Forward t hist keep root i)
  have step : ∀ a b, keep ≤ b → Edge t hist a b → Forward t hist keep root a →
      Forward t hist keep root b := by
    intro a b le edge path
    by_cases early : stamp hist a ≤ stamp hist b
    · exact .step path le edge early
    · have linked : Connected t hist keep root b := fun p c =>
        (path.component first.1 p c).trans (edge.connected (path.retained first.1) le p c)
      exact predecessors f first path le edge.swap (by omega) rfl linked
  have ok : ClosedBits t hist keep colour := by
    intro d g born a b la lb ha hb
    have e : Edge t hist a b := ⟨_,_,born,ha,hb⟩
    simp only [colour,decide_eq_decide]
    exact ⟨step a b lb e,step b a la e.swap⟩
  have eq := member colour ok
  have here : colour root = true := decide_eq_true Forward.refl
  exact of_decide_eq_true (eq.symm.trans here)

theorem least (P : Nat → Prop) (x : Nat) (h : P x) :
    ∃ a, P a ∧ ∀ b, P b → a ≤ b := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases small : ∃ b, b < x ∧ P b
    · obtain ⟨b,lt,ok⟩ := small
      exact ih b lt ok
    · exact ⟨_,h,fun b e => Nat.le_of_not_gt (fun p => small ⟨b,p,e⟩)⟩

theorem rootOf (t hist) {i keep} (le : keep ≤ i) :
    ∃ r, First t hist keep r ∧ Connected t hist keep r i ∧ r ≤ i := by
  let test := fun r => keep ≤ r ∧ Connected t hist keep r i
  obtain ⟨r,⟨live,edge⟩,min⟩ := least test i ⟨le,fun _ _ => rfl⟩
  refine ⟨r,⟨live,?_⟩,edge,min i ⟨le,fun _ _ => rfl⟩⟩
  intro x lx e
  exact stampMono _ (min x ⟨lx,fun p h => (e p h).symm.trans (edge p h)⟩)

/-- A suffix beginning at an actual pass boundary removes all
    earlier demands. Any retained choice has a strictly later stamp. -/
theorem strictCut {v l n m past x f j k} {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a z c e) {y} (le : n ≤ y) (lt : y < j) :
    n ≤ stamp hist y := by
  induction r with
  | done => omega
  | step _ _ _ _ ih => exact ih le lt
  | @gate d s t x l n j u m h k b z f hist past g ok a deck next e r ready jump op sub ih =>
    have ge := (bounds op).1
    by_cases early : y < j
    · have stable : ∀ {v l n m past x f j k hist} {a : D v} {z : Deck l} {c : D x} {e : Deck f},
          Run n m past j k hist a z c e → y < n → stamp hist y = stamp past y := by
        intro v l n m past x f j k hist a z c e steps
        induction steps with
        | done => exact fun _ => rfl
        | step _ _ _ _ ih => exact ih
        | gate _ _ op _ ih =>
          intro lt
          rw [ih (Nat.lt_of_lt_of_le lt (bounds op).1),stamp,if_pos lt]
      rw [stable sub early,stamp,if_neg (Nat.not_lt_of_ge le)]
      exact Nat.le_refl _
    · exact Nat.le_trans ge (ih (by omega) lt)

/-- Take a retained part containing an odd count on the later path.
    Its earliest member has a strictly later birth than the old root
    and is reachable by a directed path in the original graph. -/
theorem strictPart {v l n m past x f j k early root w}
    {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (run : Run n m past j k hist a z c e) (forest : Forest t j k hist)
    (first : First t hist early root) (prior : root < n)
    (range : RangeList n j w) (odd : sumBits (part t hist early root) w = true) :
    ∃ next, First t hist n next ∧ n ≤ next ∧ next < j ∧
      stamp hist root < stamp hist next ∧ Forward t hist early root next ∧
      sumBits (part t hist n next) w = true := by
  have le := first.1
  obtain ⟨i,lo,hi,sub,eq,inside⟩ := refineOdd (keep:=n) (by omega) range odd
  obtain ⟨next,start,conn,bound⟩ := rootOf t hist lo
  have ge := start.1
  have lt := strictCut run ge (by omega)
  have sr := stampLe hist root
  have within := inside next (fun p h => (conn p h).symm)
  refine ⟨next,start,ge,by omega,by omega,directed forest first within,?_⟩
  rw [sameBits conn,eq]

#print axioms noJoin
#print axioms findPart
#print axioms clique
#print axioms directed
#print axioms strictPart
end Cut17.Numbered.Shadow

````
