# cert/Suffix.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Chains

namespace Cut17

/-- The suffixes of a longest directed path. At each pass one refined
    component with odd count must be selected. A list may be empty,
    but its total parity must be odd for a valid step. -/
structure Part where
  birth : Nat
  height : Nat
  oddCount : Bool

def parity (l : List Part) : Bool :=
  l.foldr (fun p b => xor p.oddCount b) false

theorem select {l : List Part} (h : parity l = true) :
    ∃ p ∈ l, p.oddCount = true := by
  induction l with
  | nil => cases h
  | cons p ps ih =>
    cases eq : p.oddCount with
    | true => exact ⟨p,List.mem_cons_self,eq⟩
    | false =>
      have step : parity ps = true := by simpa [parity,eq] using h
      obtain ⟨q,m,e⟩ := ih step
      exact ⟨q,List.mem_cons_of_mem _ m,e⟩

/-- A root is indexed by the pass of its first opening and by
    the height of its written group. In a refined suffix, birth is
    the first retained pass. A different, later root must lie strictly
    down a directed path. The next suffix starts strictly later. -/
def Suffix (b h t : Nat) : Nat → Prop
  | 0 => True
  | n+1 => ∃ l : List Part, parity l = true ∧
      ∀ p ∈ l, p.oddCount = true → p.birth = t ∧ 0 < p.height ∧
        p.height ≤ h ∧ (b < t → p.height < h) ∧
        ∃ t', p.birth < t' ∧ Suffix p.birth p.height t' n

theorem Suffix.bound {b h t n} (a : Suffix b h t n) :
    n ≤ h ∧ (b < t → 0 < n → n < h) := by
  induction n generalizing b h t with
  | zero => omega
  | succ n ih =>
    unfold Suffix at a
    obtain ⟨l,odd,every⟩ := a
    obtain ⟨p,m,e⟩ := select odd
    obtain ⟨birth,pos,le,strict,t',late,sub⟩ := every p m e
    have small := ih sub
    have strictNext := small.2 late
    omega

/-- Source groups appear in reverse containment order. An opening
    is either kept for its parent or consumed once. For a kept root
    its birth precedes the current pass. Each entry includes its
    independent continuation through the longest directed path. -/
inductive Itinerary : Word → List (Nat × Nat) → Prop where
  | done {v} : Itinerary [] v
  | descend {b t i j u v} : Suffix b j t i → Itinerary u v →
      Itinerary (i::u) ((b,j)::v)
  | repeatRoot {b t i j u v} : b < t → 0 < i → Suffix b j t i →
      Itinerary u ((b,j)::v) → Itinerary (i::u) ((b,j)::v)

theorem Itinerary.follows {u v} (a : Itinerary u v) : Follows u (v.map Prod.snd) := by
  induction a with
  | done => exact .done
  | descend path _ ih => exact .next path.bound.1 ih
  | repeatRoot earlier pos path _ ih => exact .held (path.bound.2 earlier pos) ih

def Traces (u v : F17.Ty) : Prop :=
  ∀ w ∈ paths u, ∃ l : List (Nat × Nat), l.map Prod.snd ∈ paths v ∧ Itinerary w l

theorem Traces.transfer {u v} (a : Traces u v) : Transfer u v := by
  intro w hw
  obtain ⟨l,mem,walk⟩ := a w hw
  exact ⟨_,mem,walk.follows⟩

#print axioms Suffix.bound
#print axioms Traces.transfer
end Cut17

````
