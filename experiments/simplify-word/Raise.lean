import Visit
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

variable {t d : Ty} {b : Visit t d} {bits : Nat → Bool}

def Hit (p : Stop b) (bits : Nat → Bool) (i : Nat) :=
  ∃ y, p.l[i]? = some (.inst y) ∧ sumBits bits (route y) = true

def High (f : MapTo) (low high : Nat) (bits : Nat → Bool) (k : Nat) :=
  ∃ i, low ≤ i ∧ i < high ∧ bits i = true ∧ ∃ z, Tall (f i) z ∧ k ≤ z

theorem someBit {lo hi w} (r : RangeList lo hi w) (h : sumBits bits w = true) :
    ∃ i, lo ≤ i ∧ i < hi ∧ bits i = true := by
  induction w generalizing hi with
  | nil => cases h
  | cons i w ih =>
    cases e : bits i with
    | true => exact ⟨_,r.1,r.2.1,e⟩
    | false =>
      obtain ⟨j,le,lt,on⟩ := ih r.2.2 (by simpa [sumBits,e] using h)
      exact ⟨_,le,Nat.lt_trans lt r.2.1,on⟩

/-- Extend an arbitrary test. Any new positive supporting k imposes k+1
on some old positive, without choosing an individual old root. -/
theorem raiseTest (p : Stop b) {f keep} (lay : Layout t p.k p.hist f)
    (back : ∀ i, i < b.n → f i = b.map i) (valid : ClosedBits t b.past keep bits) :
    ∃ c, ClosedBits t p.hist keep c ∧ (∀ i, i < b.n → c i = bits i) ∧
      ∀ k, High f b.n p.k c k → keep ≤ b.n → High b.map keep b.n bits (k+1) := by
  obtain ⟨u,stay,ok,_⟩ := propagate p.run p.old p.track entering (cutValid p.old valid)
  let P := fun i => ∃ j, keep ≤ j ∧ j < b.n ∧ bits j = true ∧ Forward t p.hist keep j i
  obtain ⟨c,closed,fixed,support⟩ := sweep (P:=P) (limit:=b.n) p.forest (closedColour ok)
    (fun i lo hi on => ⟨i,lo,hi,(stay.1 _ hi).symm.trans on,.refl⟩)
    (by
      rintro i j _ hj e le ⟨r,lo,hi,on,path⟩
      exact ⟨_,lo,hi,on,.step path hj e le⟩)
  refine ⟨c,closed,fun i lt => (fixed i lt).trans (stay.1 _ lt),?_⟩
  rintro k ⟨i,lo,hi,on,z,len,ge⟩ le
  obtain ⟨j,l,h,yes,path⟩ := (support i (by omega) hi on).2
  obtain ⟨w,big,_,strict⟩ := projectLength lay path len
  have := stampLe p.hist j
  have := strictCut p.run lo hi
  rw [back j h] at big
  exact ⟨j,l,h,yes,w,big,Nat.lt_of_le_of_lt ge (strict (by omega))⟩

structure Signal (b : Visit t d) (low keep slot : Nat) (bits : Nat → Bool) : Prop where
  member : (low,keep) ∈ b.starts
  le : low ≤ b.j
  bound : keep ≤ b.n
  valid : ClosedBits t b.past keep bits
  bare : ∃ y, low ≤ y ∧ full (b.s slot) = .ext y ∧ full (b.a slot) = .ext y
  odd : (flips (cutInk t b.past keep bits) (b.s slot) ^^
    flips (cutInk t b.past keep bits) (b.a slot)) = true

theorem Signal.move {low keep slot} (h : Signal b low keep slot bits) (p : Stop b)
    {f} (lay : Layout t p.k p.hist f) (back : ∀ i, i < b.n → f i = b.map i) :
    ∃ c, ClosedBits t p.hist keep c ∧
      (flips (cutInk t p.hist keep c) (b.s slot) ^^ flips (cutInk t p.hist keep c) (b.a slot)) = true ∧
      (∀ k, High f b.n p.k c k → High b.map keep b.n bits (k+1)) ∧
      (∀ k, High f keep p.k c k → High b.map keep b.n bits k) := by
  obtain ⟨c,ok,stay,lift⟩ := raiseTest p lay back h.valid
  have keepBits : Retain b.n 0 (cutInk t b.past keep bits) (cutInk t p.hist keep c) :=
    ⟨stay,by intros; omega⟩
  refine ⟨_,ok,?_,fun _ e => lift _ e h.bound,?_⟩
  · rw [unchangedCount keepBits (b.slots _).1,unchangedCount keepBits (b.slots _).2,h.odd]
  · rintro k ⟨i,l,r,on,w,tall,ge⟩
    by_cases before : i < b.n
    · rw [back i before] at tall
      exact ⟨_,l,before,(stay i before).symm.trans on,w,tall,ge⟩
    obtain ⟨j,a,z,y,v,big,le⟩ := lift k ⟨i,by omega,r,on,w,tall,ge⟩ h.bound
    exact ⟨_,a,z,y,v,big,by omega⟩

theorem follow {x : Site} {u slot} (path : InScope x u slot)
    {a : Visit t x.ty} (p : Stop a) {f} (lay : Layout t p.k p.hist f)
    (ok : ClosedBits t p.hist a.n bits) (hit : Hit p bits x.pos) :
    ∃ (c : Visit t u) (test : Nat → Bool), Signal c a.j a.n slot test ∧
      ∀ k, High c.map a.n c.n test k → High f a.n p.k bits k := by
  induction path with
  | fresh dom wire =>
    obtain ⟨_,_,pick⟩ := dom.pick p.walk
    cases p.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨_,y,e,fr,left,right⟩ := projected p.walk pick wire a.s
      obtain ⟨_,e',on⟩ := hit
      cases e.symm.trans e'
      refine ⟨p.child pick tree lay,bits,⟨List.mem_cons_self,Nat.le_add_right _ _,
        (history p.run).1,ok,?_,?_⟩,fun _ h => h⟩
      · simp only [Stop.child,left,right]
        exact ⟨_,Nat.le_add_right _ _,fr,rfl⟩
      · simp only [Stop.child,left,right,flips,Bool.xor_false]
        exact (counted _ y).trans on
  | @pass _ _ _ slot _ dom ih =>
    obtain ⟨c,_,h,up⟩ := ih
    obtain ⟨q⟩ := c.stop
    obtain ⟨g,gl,eq⟩ := q.extension
    obtain ⟨test,col,odd,_,lift⟩ := h.move q gl eq
    obtain ⟨_,_,pick⟩ := dom.pick q.walk
    cases q.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨left,right⟩ := retained q.walk pick c.s (r:=slot)
      refine ⟨q.child pick tree gl,test,⟨List.mem_cons_of_mem _ h.member,
        Nat.le_trans h.le (Nat.le_add_right _ _),Nat.le_trans h.bound (history q.run).1,
        col,?_,?_⟩,fun k e => up k (lift k e)⟩
      · obtain ⟨y,lo,ey,ey'⟩ := h.bare
        simp only [Stop.child,left,right]
        exact ⟨y,lo,ey',ey⟩
      · simp only [Stop.child,left,right]
        rw [Bool.xor_comm,odd]

theorem across {f keep low i j k u} (p : Stop b) (lay : Layout t p.k p.hist f)
    (valid : ClosedBits t p.hist keep bits) (le : low ≤ b.j)
    (mem : (low,keep) ∈ (b.j,b.n)::b.starts)
    (dom : Domain d k u) (hx : LocalAt d k u i) (hy : LocalAt d k u j)
    (hit : Hit p bits i) : Hit p bits j := by
  obtain ⟨_,_,pick⟩ := dom.pick p.walk
  obtain ⟨q,loc,_⟩ := p.incidentBits lay valid pick le mem
  obtain ⟨_,_,e,eq⟩ := loc i hx
  obtain ⟨_,e',on⟩ := hit
  cases e.symm.trans e'
  rw [eq] at on
  rw [on] at loc
  exact (loc j hy).2

theorem highOfHit {x : Site} {len} (path : Tall x len)
    {a : Visit t x.ty} (p : Stop a) {f} (lay : Layout t p.k p.hist f)
    (ok : ClosedBits t p.hist a.n bits) (hit : Hit p bits x.pos) :
    High f a.n p.k bits len := by
  induction path generalizing bits f with
  | one bind =>
    obtain ⟨_,e,_,range,_⟩ := onlyHere p.walk p.times bind
    obtain ⟨_,e',on⟩ := hit
    cases e.symm.trans e'
    obtain ⟨i,l,r,yes⟩ := someBit range on
    exact ⟨_,l,r,yes,_,.one (lay.bound i r),Nat.le_refl _⟩
  | same horiz _ ih =>
    cases horiz with
    | share dom hx hy => exact ih p lay ok (across p lay ok (Nat.le_refl _) List.mem_cons_self dom hx hy hit)
  | down vert _ ih =>
    cases vert with
    | share scope dom use localAt =>
      obtain ⟨c,_,h,up⟩ := follow scope p lay ok hit
      obtain ⟨q⟩ := c.stop
      obtain ⟨g,gl,back⟩ := q.extension
      obtain ⟨test,col,odd,lift,_⟩ := h.move q gl back
      obtain ⟨_,_,pick⟩ := dom.pick q.walk
      obtain ⟨v,loc,prev⟩ := q.incidentBits gl col pick h.le (List.mem_cons_of_mem _ h.member)
      obtain ⟨y,lo,_,bare⟩ := h.bare
      have eq := prev _ use y lo bare
      rw [odd] at eq
      rw [← eq] at loc
      exact up _ (lift _ (ih q gl (narrow h.bound col) (loc _ localAt).2))

#print axioms highOfHit
end Cut17.Numbered.Shadow
