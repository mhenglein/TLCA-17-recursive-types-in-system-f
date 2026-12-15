# cert/Region.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Projection
open F17 FirstPass
namespace Cut17.Numbered.Shadow

def Inside (x : Site) (d : Ty) := ∃ u, Owns x u ∧ Within d u

theorem Inside.under {x d a} (h : Inside x d) (s : Within a d) : Inside x a := by
  obtain ⟨u,e,w⟩ := h
  exact ⟨u,e,s.trans w⟩

theorem backAll {d i} (h : UsesSlot d (i+1)) : UsesSlot (.all d) i := by
  suffices f : ∀ a k, UsesSlot.go (i+1) a k → UsesSlot.go i a (k+1) from f d 0 h
  intro a
  induction a with
  | var j => intro k h; simp only [UsesSlot.go] at *; omega
  | arr _ _ ih jh => exact fun k e => Or.imp (ih k) (jh k) e
  | all _ ih => exact fun k => ih (k+1)

theorem outward {d k u i} (h : Domain d k u)
    (e : UsesSlot u (i+(wires d k).length)) : UsesSlot d i := by
  induction h generalizing i with
  | here => exact .inl e
  | arr _ ih =>
    simp only [wires,List.length_map] at e
    exact .inr (ih e)
  | @all d k u h ih =>
    apply backAll
    apply ih
    simp only [wires,List.length_append,List.length_map,List.length_cons,List.length_nil] at e
    rwa [show i+1+(wires d k).length = i+((wires d k).length+1) by omega]

theorem incident {x d i} (path : InScope x d i) (e : UsesSlot d i) : Inside x d := by
  induction path with
  | fresh dom ix => exact ⟨_,.child dom ⟨_,ix,e⟩,.self⟩
  | pass _ dom ih => exact (ih (outward dom e)).under (.step dom .self)

theorem Vertical.owns {x y} (e : Vertical x y) : Inside x y.ty := by
  cases e with
  | share old dom slot _ => exact incident old (outward dom slot)

theorem forwardInside {t n hist map keep i j d} (lay : Layout t n hist map)
    (h : Forward t hist keep i j) (endAt : Inside (map j) d) : Inside (map i) d := by
  induction h with
  | refl => exact endAt
  | step _ _ edge le ih =>
    apply ih
    obtain ⟨u,own,w⟩ := endAt
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · exact ⟨_,.same (lay.horizontal _ _ edge eq) own,w⟩
    · have vert := (lay.vertical _ _ edge lt).owns
      suffices nested : ∀ x u, Owns x u → Within u x.ty from
        vert.under (w.trans (nested _ _ own))
      intro x u a
      induction a with
      | child d _ => exact .step d .self
      | same e _ ih => cases e; exact ih

/-- Each active bit-one gate lies under a domain of the chosen
    group. Choices created after the cut lie there as well. -/
structure Region (t : Ty) (hist : List Event) (map : MapTo) (limit cut : Nat)
    (root : Site) (p : Ink) : Prop where
  gate : ∀ a g, Born t hist a g → p.gate g.birth = true → Inside root a
  born : ∀ i, cut ≤ i → i < limit → p.bit i = true → Inside root (map i).ty

theorem initialRegion {t hist n m map i} (f : Forest t n m hist) (lay : Layout t n hist map)
    (first : First t hist 0 i) :
    Region t hist map n n (map i) (cutInk t hist 0 (part t hist 0 i)) := by
  refine ⟨?_,fun _ _ _ => by omega⟩
  intro a g born on
  obtain ⟨a',g',other,eq,j,_,used,col⟩ := gateBit.mp on
  obtain ⟨rfl,rfl⟩ := uniqueBirth f other born eq
  obtain ⟨r,ix,slot⟩ := incidenceAt used
  have path := directed f first (part_on.mp col)
  exact forwardInside lay path (incident (lay.scopeAt _ _ born r j ix) slot)

theorem regionStep {t hist n m d g a b j k l u map cut root p} {z : Deck l} {r : Deck u}
    (f : Forest t n m hist) (born : Born t hist d g)
    (op : Opening hist.length g.path d a b g.slots 0 n j z r m k)
    (old : Region t hist map n cut root p)
    (bits : Respect p ⟨g,d,a,b,n,j,m,k⟩) :
    Region t (⟨g,d,a,b,n,j,m,k⟩::hist) (update map n d) j cut root p := by
  constructor
  · intro x tag live pos
    cases live with
    | prior w => exact old.gate _ _ w pos
    | fresh w =>
      have scopeG := scope f born
      obtain ⟨lo,hi⟩ := birthBound op scopeG.2.2 scopeG.2.1 w
      obtain ⟨_,dom,_⟩ := projectGate w scopeG.2.1
      have on := (bits.2.2 _ lo hi.1).symm.trans pos
      exact (old.gate _ _ born on).under (.step dom .self)
  · intro i le lt pos
    unfold update
    split
    · exact old.born i le (by assumption) pos
    · exact old.gate _ _ born ((bits.2.1 i (by simp only;omega) lt).symm.trans pos)

theorem extendRegion {v l n m past x f j k hist t map cut root p u}
    {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a z c e)
    (h : Forest t n m past) (head : Track (Born t past) a) (args : All (Born t past) z)
    (old : Layout t n past map) (live : Region t past map n cut root p)
    (stay : Retain n m p u) (paint : Since u past hist) :
    ∃ next, Layout t j hist next ∧ (∀ i, i < n → next i = map i) ∧
      Region t hist next j cut root u := by
  have start : Region t past map n cut root u := by
    constructor
    · intro d g b bit
      rw [stay.2 _ (scope h b).1] at bit
      exact live.gate d g b bit
    · intro i lo hi bit
      rw [stay.1 i hi] at bit
      exact live.born i lo hi bit
  clear live stay p
  induction r generalizing map with
  | done => exact ⟨_,old,fun _ _ => rfl,start⟩
  | step _ _ mv _ ih =>
    obtain ⟨c,d⟩ := moveKeep mv head args
    exact ih h c d old paint start
  | @gate d s t' x l n j w m h' k y z f hist past g ok a b c e r ready jump op sub ih =>
    let ev : Event := ⟨g,d,s,t',n,j,m,h'⟩
    obtain ⟨more,eq⟩ := (history sub).2.2
    have here := paint more ev past eq (Nat.le_refl _)
    have rest : Since u (ev::past) hist :=
      fun a b c e lt => paint a b c e (Nat.le_trans (Nat.le_succ _) lt)
    obtain ⟨next,lay,prev,inside⟩ := ih (.add h head.1 op)
      (trackMono head.2 (fun _ _ e => .prior e))
      (openKeep op (fun _ _ e => .fresh e) (allMono args (fun _ _ e => .prior e)))
      (stepMap h old head.1 op) rest (regionStep h head.1 op start here)
    refine ⟨_,lay,?_,inside⟩
    intro i lt
    rw [prev i (Nat.lt_of_lt_of_le lt (bounds op).1)]
    exact if_pos lt

/-- If a newly selected component still contains an old vertex,
    that vertex belongs to the old selected component. Otherwise
    the earliest representative is in the owned region. -/
theorem nextRoot {t past hist n j m i x} {map next : MapTo} {p}
    (cut : Region t hist next j n (map i) p)
    (col : Coloured t hist 0 p)
    (stay : Retain n m (cutInk t past 0 (part t past 0 i)) p)
    (olderHistory : ∃ more, hist = more ++ past)
    (pos : p.bit x = true) (lt : x < j) :
    Connected t hist 0 i x ∨
      ∃ y, First t hist 0 y ∧ Connected t hist 0 y x ∧ n ≤ y ∧ y < j ∧
        Inside (map i) (next y).ty := by
  obtain ⟨y,start,edge,le⟩ := rootOf t hist (Nat.zero_le x)
  have on := (edge _ (closedColour col)).trans pos
  by_cases prior : y < n
  · rw [stay.1 _ prior] at on
    have connect : Connected t past 0 i y := part_on.mp on
    obtain ⟨_,eq⟩ := olderHistory
    exact .inl (fun _ v => (connect _ (projectOld (fun _ _ => agedBorn eq) v)).trans (edge _ v))
  · exact .inr ⟨_,start,edge,by omega,by omega,cut.born _ (by omega) (by omega) on⟩

#print axioms initialRegion
#print axioms extendRegion
#print axioms nextRoot
end Cut17.Numbered.Shadow

````
