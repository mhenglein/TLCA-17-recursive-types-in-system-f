# cert/Length.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Node
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

theorem wireBinder {d k i} (h : i ∈ wires d k) : Binder d i := by
  induction d generalizing i k with
  | var => simp [wires] at h
  | arr a d _ ih =>
    cases k with
    | zero => simp [wires] at h
    | succ k =>
      obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
      exact .arr (ih mem)
  | all d ih =>
    cases k with
    | zero => simp [wires] at h
    | succ k =>
      rcases List.mem_append.mp h with e|e
      · obtain ⟨i,mem,rfl⟩ := List.mem_map.mp e
        exact .all (ih mem)
      · obtain rfl := List.mem_singleton.mp e
        exact .first

theorem InScope.bind {x d r} (h : InScope x d r) : Binder x.ty x.pos := by
  induction h with
  | fresh _ e => exact wireBinder (List.mem_of_getElem? e)
  | pass _ _ ih => exact ih

theorem Tall.bind {x len} (h : Tall x len) : Binder x.ty x.pos := by
  cases h with
  | one b => exact b
  | same e _ =>
    cases e with
    | share _ left _ =>
      obtain ⟨_,ix,_⟩ := left
      exact wireBinder (List.mem_of_getElem? ix)
  | down e _ =>
    cases e with
    | share scope _ _ _ => exact scope.bind

/-- A full component may extend further into the past. In that case
    the gain is strict, even if the earlier root will be reused. -/
theorem fullLength {t x len} (path : Tall x len) {b : Visit t x.ty} (p : Stop b)
    {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist 0 r) (odd : Count p 0 r x.pos) :
    ∃ z, Tall (f r) z ∧ len ≤ z ∧ (r < b.n → len < z) := by
  obtain ⟨w,range,on,again⟩ := p.interval path.bind odd
  obtain ⟨i,lo,hi,_,bit,inside⟩ := refineOdd (Nat.zero_le b.n) range on
  obtain ⟨y,start,edge,le⟩ := rootOf t p.hist lo
  have same := inside y (fun u h => (edge u h).symm)
  rw [← sameBits edge] at bit
  obtain ⟨z,tall,ge⟩ := lengthAt path p lay start (by omega) (again _ _ bit)
  obtain ⟨z',big,ge',lt⟩ := projectLength lay (directed p.forest first same) tall
  refine ⟨_,big,by omega,?_⟩
  intro h
  have old := stampLe p.hist r
  have new := strictCut p.run start.1 (by omega)
  exact Nat.lt_of_le_of_lt ge (lt (by omega))

variable {t d : Ty} {b : Visit t d}

def Based (b : Visit t d) := ∃ low, low ≤ b.j ∧ (low,0) ∈ (b.j,b.n)::b.starts

theorem childBased (p : Stop b) {u a g w x} {label : D x}
    (pick : Pick (showEnv b.a) d (drop p.l) u a g w)
    (tree : Both t ((b.j,b.n)::b.starts) a (through b.a p.l u)
      (through b.s (enter b.s b.j d) u) (b.j+u) (b.j+width d) p.k p.h p.hist label)
    {f} (lay : Layout t p.k p.hist f) (base : Based b) :
    Based (p.child pick tree lay) := by
  obtain ⟨x,le,mem⟩ := base
  exact ⟨x,Nat.le_trans le (Nat.le_add_right _ _),List.mem_cons_of_mem _ mem⟩

def Differ (b : Visit t d) (p : Ink) :=
  ∃ r, UsesSlot d r ∧ (flips p (b.s r) ^^ flips p (b.a r)) = true

theorem ownedVisit {x : Site} {u} (own : Owns x u) {a : Visit t x.ty} (start : Based a)
    (p : Stop a) {f r} (lay : Layout t p.k p.hist f) (odd : Count p 0 r x.pos) :
    ∃ c : Visit t u, Based c ∧ c.n = p.k ∧ c.m = p.h ∧ c.past = p.hist ∧
      c.map = f ∧ Differ c (colour t p.hist 0 r) := by
  induction own with
  | child dom localAt =>
    obtain ⟨_,_,pick⟩ := dom.pick p.walk
    cases p.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨slot,wire,used⟩ := localAt
      obtain ⟨_,y,e,_,left,right⟩ := projected p.walk pick wire a.s
      obtain ⟨_,e',on⟩ := odd
      cases e.symm.trans e'
      refine ⟨_,childBased p pick tree lay start,rfl,rfl,rfl,rfl,slot,used,?_⟩
      simp only [Stop.child,left,right,flips,Bool.xor_false]
      exact (counted _ y).trans on
  | same eq _ ih =>
    cases eq with
    | share dom hx hy =>
      obtain ⟨low,le,mem⟩ := id start
      obtain ⟨_,_,pick⟩ := dom.pick p.walk
      obtain ⟨q,loc,_⟩ := p.incidentBits (r:=r) lay pick le mem
      obtain ⟨_,y,e,eq⟩ := loc _ hx
      obtain ⟨_,e',on⟩ := odd
      cases e.symm.trans e'
      rw [eq] at on
      rw [on] at loc
      exact ih ⟨low,le,mem⟩ p lay (loc _ hy).2

#print axioms fullLength
#print axioms ownedVisit
end Cut17.Numbered.Shadow

````
