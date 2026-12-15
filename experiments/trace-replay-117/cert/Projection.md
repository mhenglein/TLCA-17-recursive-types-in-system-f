# cert/Projection.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Endpoint
open F17 FirstPass
namespace Cut17.Numbered.Shadow

def position : Ty → Nat → Nat
  | .var _, _ => 0
  | .arr _ d, i => position d i + 1
  | .all _, 0 => 0
  | .all d, i+1 => position d i + 1

/-- Projection of a choice index in the interval of a demand. -/
theorem writtenOpening {ev path d s t w pos n j l u m k} {z : Deck l} {r : Deck u}
    (op : Opening ev path d s t w pos n j z r m k)
    {x} (lo : n ≤ x) (hi : x < j) : Binder d (position d (x-n)) := by
  induction op with
  | stop => omega
  | arr _ _ ih => exact .arr (ih lo hi)
  | @all d s t w pos n j l u a m k z r _ ih =>
    by_cases eq : n = x
    · rw [eq,Nat.sub_self]; exact .first
    · rw [show x-n=x-(n+1)+1 by omega]
      exact .all (ih (by omega) hi)

/-- The interface to an emitted gate. Inherited assignments shift
    by exactly the number of universals preceding that arrow. -/
def Matches (d : Ty) (w : List Nat) (n k : Nat) (g : Tag) :=
  ∀ r x, g.slots[r]? = some x →
    (x < n ∧ ∃ i, w[i]? = some x ∧ r = i+(wires d k).length) ∨
    (n ≤ x ∧ (wires d k)[r]? = some (position d (x-n)))

theorem projectGate {ev path d w pos n m a g}
    (em : Emits ev path d w pos n m a g) (well : Bounded n w) :
    ∃ k, Domain d k a ∧ Matches d w n k g := by
  induction em with
  | here =>
    exact ⟨_,.here,fun r x e => .inl ⟨well.2 _ (List.mem_of_getElem? e),r,e,rfl⟩⟩
  | @skip b d w pos n m a g sub ih =>
    obtain ⟨k,dom,cells⟩ := ih well
    refine ⟨_,.arr dom,?_⟩
    intro r x ix
    rcases cells _ _ ix with ⟨lt,i,atI,e⟩|⟨ge,atI⟩
    · exact .inl ⟨lt,i,atI,by simp only [wires,List.length_map]; exact e⟩
    · exact .inr ⟨ge,by simp [wires,atI,position]⟩
  | @all d w pos n m a g sub ih =>
    obtain ⟨k,dom,cells⟩ := ih (hereBound well)
    refine ⟨_,.all dom,?_⟩
    intro r x ix
    rcases cells _ _ ix with ⟨lt,i,atI,e⟩|⟨ge,atI⟩
    · cases i with
      | zero =>
        simp at atI
        subst x
        refine .inr ⟨Nat.le_refl _,?_⟩
        simp only [wires,Nat.sub_self,position,e,Nat.zero_add]
        rw [List.getElem?_append_right (by simp),List.length_map,Nat.sub_self]
        rfl
      | succ i =>
        have z : w[i]? = some x := atI
        exact .inl ⟨well.2 x (List.mem_of_getElem? z),i,z,by simp [wires];omega⟩
    · have len := (List.getElem?_eq_some_iff.mp atI).choose
      refine .inr ⟨by omega,?_⟩
      simp only [wires]
      rw [List.getElem?_append_left (by simpa using len),List.getElem?_map,atI]
      rw [show x-n=x-(n+1)+1 by omega]
      rfl

theorem incidenceAt {d w i} (h : slotAt d w i) :
    ∃ r, w[r]? = some i ∧ UsesSlot d r := by
  suffices e : ∀ a k, slotAt.seen w i a k → ∃ r, w[r]? = some i ∧ UsesSlot.go r a k from e d 0 h
  intro a
  induction a with
  | var x =>
    intro k h
    obtain ⟨ge,atI⟩ := h
    exact ⟨x-k,atI,by simp only [UsesSlot.go]; omega⟩
  | arr _ _ ih jh =>
    intro k e
    rcases e with e|e
    · obtain ⟨r,ix,used⟩ := ih _ e
      exact ⟨r,ix,.inl used⟩
    · obtain ⟨r,ix,used⟩ := jh _ e
      exact ⟨r,ix,.inr used⟩
  | all _ ih => exact fun k => ih (k+1)

abbrev MapTo := Nat → Site

structure Layout (t : Ty) (n : Nat) (past : List Event) (f : MapTo) : Prop where
  bound : ∀ i, i < n → Binder (f i).ty (f i).pos
  below : ∀ i, i < n → Within (f i).ty t
  gate : ∀ d g, Born t past d g → Within d t
  scopeAt : ∀ d g, Born t past d g → ∀ r x, g.slots[r]? = some x → InScope (f x) d r
  horizontal : ∀ i j, Edge t past i j → stamp past i = stamp past j → Horizontal (f i) (f j)
  vertical : ∀ i j, Edge t past i j → stamp past i < stamp past j → Vertical (f i) (f j)

theorem Within.trans {d x t} (u : Within x d) (h : Within d t) : Within x t := by
  induction h with
  | self => exact u
  | step d _ ih => exact .step d (ih u)

theorem emptyMap (t : Ty) : Layout t 0 [] (fun _ => ⟨t,0⟩) := by
  constructor
  · intro _ h; omega
  · intro _ h; omega
  · intro _ _ h; cases h; exact .self
  · intro _ _ h; cases h; simp [rootTag]
  all_goals
    rintro _ _ ⟨_,_,born,a,_⟩
    cases born
    obtain ⟨r,ix,_⟩ := incidenceAt a
    simp [rootTag] at ix

def update (f : MapTo) (n : Nat) (d : Ty) (i : Nat) : Site :=
  if i < n then f i else ⟨d,position d (i-n)⟩

theorem localName {d w n k g a i} (h : Matches d w n k g)
    (ge : n ≤ i) (slot : slotAt a g.slots i) : LocalAt d k a (position d (i-n)) := by
  obtain ⟨r,ix,used⟩ := incidenceAt slot
  rcases h _ _ ix with ⟨lt,_⟩|⟨_,link⟩
  · omega
  · exact ⟨r,link,used⟩

theorem stepMap {t n m past j k g d s a l u f} {b : Deck l} {c : Deck u}
    (forest : Forest t n m past) (old : Layout t n past f) (born : Born t past d g)
    (op : Opening past.length g.path d s a g.slots 0 n j b c m k) :
    Layout t j (⟨g,d,s,a,n,j,m,k⟩::past) (update f n d) := by
  have bounded := (scope forest born).2.1
  have origin := old.gate _ _ born
  constructor
  · intro i lt
    unfold update
    split
    · exact old.bound _ (by omega)
    · exact writtenOpening op (by omega) lt
  · intro i lt
    unfold update
    split
    · exact old.below _ (by omega)
    · exact origin
  · intro x y e
    cases e with
    | prior w => exact old.gate _ _ w
    | fresh w =>
      obtain ⟨_,dom,_⟩ := projectGate w bounded
      exact Within.trans (.step dom .self) origin
  · intro x y e r z ix
    cases e with
    | prior w =>
      have low := (scope forest w).2.1.2 z (List.mem_of_getElem? ix)
      rw [update,if_pos low]
      exact old.scopeAt x y w _ _ ix
    | fresh w =>
      obtain ⟨i,dom,matchGate⟩ := projectGate w bounded
      rcases matchGate r z ix with ⟨lo,h,atH,eq⟩|⟨ge,atZ⟩
      · rw [update,if_pos lo,eq]
        exact .pass (old.scopeAt _ _ born h z atH) dom
      · rw [update,if_neg (Nat.not_lt_of_ge ge)]
        exact .fresh dom atZ
  · intro x y edge same
    have sx := stampLe past x
    have sy := stampLe past y
    simp only [stamp] at same
    by_cases lo : x < n
    · have ly : y < n := by split at same <;> split at same <;> omega
      simp only [if_pos lo,if_pos ly] at same
      simp only [update,if_pos lo,if_pos ly]
      exact old.horizontal x y (edge.shrink born lo ly) same
    have ly : ¬ y < n := by split at same <;> split at same <;> omega
    simp only [update,if_neg lo,if_neg ly]
    obtain ⟨_,_,w,l,r⟩ := edge
    cases w with
    | prior w => have := atBound (scope forest w).2.1 l; omega
    | fresh w =>
      obtain ⟨_,dom,mat⟩ := projectGate w bounded
      exact .share dom (localName mat (by omega) l) (localName mat (by omega) r)
  · intro x y edge lt
    have sx := stampLe past x
    have sy := stampLe past y
    simp only [stamp] at lt
    have lo : x < n := by split at lt <;> split at lt <;> omega
    by_cases ly : y < n
    · simp only [if_pos lo,if_pos ly] at lt
      simp only [update,if_pos lo,if_pos ly]
      exact old.vertical x y (edge.shrink born lo ly) lt
    simp only [update,if_pos lo,if_neg ly]
    obtain ⟨_,_,w,l,r⟩ := edge
    cases w with
    | prior w => have := atBound (scope forest w).2.1 r; omega
    | fresh w =>
      obtain ⟨_,dom,mat⟩ := projectGate w bounded
      obtain ⟨slot,ix,free⟩ := incidenceAt l
      rcases mat _ _ ix with ⟨_,h,atH,eq⟩|⟨ge,_⟩
      · rw [eq] at free
        exact .share (old.scopeAt _ _ born _ _ atH) dom free (localName mat (by omega) r)
      · exact False.elim (Nat.not_le_of_gt lo ge)

theorem extendMap {v l n m past x f j k hist t map}
    {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a z c e)
    (h : Forest t n m past) (head : Track (Born t past) a) (args : All (Born t past) z)
    (old : Layout t n past map) :
    ∃ next, Layout t j hist next ∧ ∀ i, i < n → next i = map i := by
  induction r generalizing map with
  | done => exact ⟨_,old,fun _ _ => rfl⟩
  | step _ _ mv _ ih =>
    obtain ⟨c,d⟩ := moveKeep mv head args
    exact ih h c d old
  | gate _ _ op _ ih =>
    have grown := stepMap h old head.1 op
    obtain ⟨next,lay,back⟩ := ih (.add h head.1 op) (trackMono head.2 (fun _ _ e => .prior e))
      (openKeep op (fun _ _ e => .fresh e) (allMono args (fun _ _ e => .prior e))) grown
    refine ⟨_,lay,?_⟩
    intro i lt
    rw [back i (Nat.lt_of_lt_of_le lt (bounds op).1)]
    exact if_pos lt

/-- A strict increase in demand order along a forward path
    forces an actual increase of a witnessed length at its root. -/
theorem projectLength {t n hist map keep x y k} (lay : Layout t n hist map)
    (walk : Forward t hist keep x y) (len : Tall (map y) k) :
    ∃ m, Tall (map x) m ∧ k ≤ m ∧ (stamp hist x < stamp hist y → k < m) := by
  induction walk generalizing k with
  | refl => exact ⟨_,len,Nat.le_refl _,fun e => False.elim (Nat.lt_irrefl _ e)⟩
  | @step a b path _ edge le ih =>
    rcases Nat.eq_or_lt_of_le le with same|strict
    · obtain ⟨m,h,lo,s⟩ := ih (.same (lay.horizontal _ _ edge same) len)
      exact ⟨_,h,lo,fun e => s (by omega)⟩
    · obtain ⟨m,h,lo,_⟩ := ih (.down (lay.vertical _ _ edge strict) len)
      exact ⟨_,h,by omega,fun _ => by omega⟩

theorem projectedStrict {v l n m past x f j k early root w hist t map}
    {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (run : Run n m past j k hist a z c e) (forest : Forest t j k hist)
    (lay : Layout t j hist map)
    (first : First t hist early root) (prior : root < n)
    (range : RangeList n j w) (odd : sumBits (part t hist early root) w = true) :
    ∃ next, First t hist n next ∧ n ≤ next ∧ next < j ∧
      sumBits (part t hist n next) w = true ∧
      ∀ h, Tall (map next) h → ∃ z, Tall (map root) z ∧ h < z := by
  obtain ⟨i,min,lo,hi,strict,dir,partOdd⟩ := strictPart run forest first prior range odd
  refine ⟨_,min,lo,hi,partOdd,?_⟩
  intro h len
  obtain ⟨_,big,_,lt⟩ := projectLength lay dir len
  exact ⟨_,big,lt strict⟩

#print axioms stepMap
#print axioms extendMap
#print axioms projectedStrict
end Cut17.Numbered.Shadow

````
