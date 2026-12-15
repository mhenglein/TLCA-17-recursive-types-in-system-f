# cert/Chains.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Source

/- Finite containment chains for the actual de Bruijn type syntax of TLCA 17.
   All chains are read from inside to outside. No equation on terms is
   assumed in the construction or in the continuation growth theorem. -/
namespace Cut17
open F17 F17.Stream CarrierAmplification CarrierAmplification.Continuation
abbrev Word := List Nat

structure Summary where
  free : List Nat
  links : List (Nat × Nat)
  paths : List Word
  deriving Repr

-- Local spine variables are even, numbered in order of introduction.
-- An inherited variable x has slot 2*x+1. Domains are captured at their
-- point of introduction, before any later universals.
def slot (depth i : Nat) :=
  if i < depth then 2*(depth-1-i) else 2*(i-depth)+1

def place (d : Nat) (s : Summary) : Summary :=
  ⟨s.free.map (slot d), s.links.map (fun p => (slot d p.1,p.2)), s.paths⟩

structure Frame where
  depth : Nat
  tip : Nat
  children : List Summary

def hits (l r : List Nat) := l.any fun i => r.contains i

-- Compute the closure of a singleton under co-occurrence in a child.
-- The frontier contains only local variables. A simple path uses at most
-- 'depth' edges. Repeated representatives yield duplicate words, harmless.
def group (f : Frame) (i : Nat) : List Nat :=
  let names := (List.range f.depth).map (2 * ·)
  (List.range f.depth).foldl (fun seen _ =>
    names.filter fun j => seen.contains j || f.children.any fun c =>
      c.free.contains j && hits c.free seen) [2*i]

def external (i : Nat) := i % 2 == 1

def level (f : Frame) (g : List Nat) : Nat :=
  1 + (f.children.flatMap Summary.links).foldl
    (fun h p => if g.contains p.1 then max h p.2 else h) 0

def inheritors (f : Frame) (g : List Nat) :=
  (f.children.filter fun c => hits c.free g).flatMap fun c =>
    (c.free.filter external).map fun i => (i / 2, level f g)

def under (f : Frame) (g : List Nat) : List Word :=
  let h := level f g
  [h] :: (f.children.filter fun c => hits c.free g).flatMap fun c =>
    c.paths.map fun w => w ++ [h]

def finish (f : Frame) : Summary :=
  let gs := (List.range f.depth).map (group f)
  let pass := (f.children.flatMap Summary.links).filter fun p => external p.1
  ⟨(((f.tip :: f.children.flatMap Summary.free).filter external).map (· / 2)),
   (pass.map fun p => (p.1 / 2, p.2)) ++ gs.flatMap (inheritors f),
   [] :: (f.children.flatMap Summary.paths ++ gs.flatMap (under f))⟩

def scan : Ty → Nat → Frame
  | .var i, d => ⟨d, slot d i, []⟩
  | .all b, d => scan b (d+1)
  | .arr s t, d =>
    let out := scan t d
    { out with children := place d (finish (scan s 0)) :: out.children }

def paths (t : Ty) := (finish (scan t 0)).paths

theorem empty (t : Ty) : [] ∈ paths t := List.mem_cons_self

-- A maximal chain exists; this proof does not need uniqueness of its
-- presentation or well-foundedness of the lex order on all finite words.
theorem best (w : Word) (l : List Word) :
    ∃ b ∈ w :: l, ∀ a ∈ w :: l, a ≤ b := by
  induction l generalizing w with
  | nil => exact ⟨w, by simp, by simp⟩
  | cons x xs ih =>
    obtain ⟨b, hb, dom⟩ := ih x
    rcases List.le_total w b with h | h
    · refine ⟨b, List.mem_cons_of_mem _ hb, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | k
      · exact h
      · exact dom a k
    · refine ⟨w, List.mem_cons_self, ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | k
      · exact List.le_refl _
      · exact List.le_trans (dom a k) h

theorem maximal (t : Ty) : ∃ b ∈ paths t, ∀ a ∈ paths t, a ≤ b := best [] _

theorem longer (w : Word) (i : Nat) : w < w ++ [i] := by
  induction w with
  | nil => exact .nil
  | cons _ _ ih => exact .cons ih

-- The new binder necessarily owns S → A. Each old chain in S can be
-- extended by this root. We do not even need its exact height.
def wrap (s : Ty) := scan (Z s) 0

theorem owns (s : Ty) :
    hits (place 1 (finish (scan (.arr s (.var 0)) 0))).free (group (wrap s) 0) = true := by
  apply List.any_eq_true.mpr
  refine ⟨0, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨0, ?_, rfl⟩
    apply List.mem_map.mpr
    exact ⟨1, List.mem_filter.mpr ⟨List.mem_cons_self,rfl⟩, rfl⟩
  · rfl

theorem extension (s : Ty) (o : s.ok 0) {w : Word} (hw : w ∈ paths s) :
    ∃ i, w ++ [i] ∈ paths (Z s) := by
  let f := wrap s
  let c := place 1 (finish (scan (.arr s (.var 0)) 0))
  have ch : f.children = [c] := by
    simp [f,wrap,Z,scan,liftClosed o,c,FiniteSpecialisation.Relative.a]
  have gm : group f 0 ∈ (List.range f.depth).map (group f) := by
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by change 0 < 1; decide),rfl⟩
  have cm : c ∈ f.children := by rw [ch]; simp
  have old : w ∈ c.paths := by
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨place 0 (finish (scan s 0)), List.mem_cons_self,hw⟩
  refine ⟨level f (group f 0), ?_⟩
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨group f 0,gm,?_⟩
  apply List.mem_cons_of_mem
  refine List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨cm, ?_⟩, List.mem_map.mpr ⟨w,old,rfl⟩⟩
  exact owns s

-- At a repeated target group the last source group in that block has
-- strictly smaller height. Without strictness, two 1s could collapse to one.
inductive Follows : Word → Word → Prop where
  | done {v} : Follows [] v
  | next {i j u v} : i ≤ j → Follows u v → Follows (i::u) (j::v)
  | held {i j u v} : i < j → Follows u (j::v) → Follows (i::u) (j::v)

theorem Follows.le {u v} (h : Follows u v) : u ≤ v := by
  induction h with
  | done => intro bad; cases bad
  | held lt _ _ => exact List.le_of_lt (.rel lt)
  | @next i j u v bound _ ih =>
    rcases Nat.eq_or_lt_of_le bound with e|lt
    · subst j
      intro bad
      cases bad with
      | rel t => exact Nat.lt_irrefl _ t
      | cons t => exact ih t
    · exact List.le_of_lt (.rel lt)

def Transfer (u v : Ty) := ∀ w ∈ paths u, ∃ b ∈ paths v, Follows w b

theorem impossible {s : Ty} (o : s.ok 0) : ¬Transfer (Z s) s := by
  intro trans
  obtain ⟨w, hw, maxw⟩ := maximal s
  obtain ⟨i, h⟩ := extension s o hw
  obtain ⟨v, hv, cmp⟩ := trans _ h
  exact (List.le_trans cmp.le (maxw v hv)) (longer w i)

#print axioms impossible
end Cut17

````
