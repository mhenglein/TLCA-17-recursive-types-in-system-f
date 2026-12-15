# cert/Node.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Region
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

/-- A recorded node with the layout on arrival. -/
structure Visit (t d : Ty) where
  starts : Starts
  s : Env
  a : Env
  v : V
  i : Nat
  j : Nat
  n : Nat
  m : Nat
  past : List Event
  seed : D v
  tree : Both t starts d s a i j n m past seed
  slots : PriorSlots n s a
  map : MapTo
  lay : Layout t n past map

variable {t d : Ty}

/-- Fix the actual head and selected children before asking any
    questions about lengths, colours, or a later cut. -/
structure Stop (b : Visit t d) where
  l : Fs
  occ : Nat
  k : Nat
  h : Nat
  hist : List Event
  deck : Deck l
  old : Forest t b.n b.m b.past
  track : Track (Born t b.past) b.seed
  early : Early b.seed b.j
  run : Run (z:=.ref b.i (at0 b.a d)) b.n b.m b.past k h hist b.seed
    (entry b.s b.j d) (.ref occ) deck
  forest : Forest t k h hist
  paints : DataAt t d b.s b.a b.i b.j b.n b.m b.past b.seed hist deck occ
  z : A
  walk : Transfers allOn true d b.j b.a l z
  kids : ∀ u a g w, Pick (showEnv b.a) d (drop l) u a g w →
    Branch t ((b.j,b.n)::b.starts) a (through b.a l u) (through b.s (enter b.s b.j d) u)
      (b.j+u) (b.j+width d) k h hist deck u

theorem Visit.stop (b : Visit t d) : Nonempty (Stop b) := by
  cases b.tree with
  | head _ old live early _ _ _ _ _ _ run _ _ f data parity kids =>
    obtain ⟨z,walk⟩ := parity
    exact ⟨⟨_,_,_,_,_,_,old,live,early,run,f,data,z,walk,kids⟩⟩

theorem Visit.prior (b : Visit t d) : OlderRule t d b.s b.a b.past b.starts := by
  cases b.tree; assumption

variable {b : Visit t d}

theorem Stop.times (p : Stop b) : OnStack (InPass b.j b.n p.k) p.l :=
  actualRange p.early p.run

theorem Stop.extension (p : Stop b) :
    ∃ f, Layout t p.k p.hist f ∧ ∀ i, i < b.n → f i = b.map i :=
  extendMap p.run p.old p.track entering b.lay

def Stop.child (p : Stop b) {u a g w x} {label : D x}
    (pick : Pick (showEnv b.a) d (drop p.l) u a g w)
    (tree : Both t ((b.j,b.n)::b.starts) a (through b.a p.l u)
      (through b.s (enter b.s b.j d) u) (b.j+u) (b.j+width d) p.k p.h p.hist label)
    {f} (lay : Layout t p.k p.hist f) : Visit t a :=
  ⟨_,_,_,_,_,_,_,_,_,_,tree,childSlots b.slots (history p.run).1 p.walk pick p.times,f,lay⟩

theorem Stop.incidentBits (p : Stop b) {f} (lay : Layout t p.k p.hist f)
    {u a g w low keep r} (pick : Pick (showEnv b.a) d (drop p.l) u a g w)
    (le : low ≤ b.j) (mem : (low,keep) ∈ (b.j,b.n)::b.starts) :
    ∃ q, (∀ i, LocalAt d u a i → Binder d i ∧
        ∃ y, p.l[i]? = some (.inst y) ∧ sumBits (part t p.hist keep r) (route y) = q) ∧
      (∀ i, UsesSlot a (i+(wires d u).length) → ∀ y, low ≤ y → full (b.a i) = .ext y →
       (flips (cutInk t p.hist keep (part t p.hist keep r)) (b.s i) ^^
        flips (cutInk t p.hist keep (part t p.hist keep r)) (b.a i)) = q) := by
  cases p.kids _ _ _ _ pick with
  | atSlot _ tree =>
    obtain ⟨q,eq⟩ := (p.child pick tree lay).prior low keep mem _ (closedPart _ _ _ _)
    obtain ⟨localEq,older⟩ := togetherAt le p.walk pick (s:=b.s) eq
    refine ⟨q,?_,older⟩
    rintro i ⟨slot,atSlot,used⟩
    exact localEq _ i used atSlot

theorem stableStamp {v l n m past x f j k hist} {a : D v} {z : Deck l} {c : D x} {e : Deck f}
    (steps : Run n m past j k hist a z c e) {y} (lt : y < n) : stamp hist y = stamp past y := by
  induction steps with
  | done => rfl
  | step _ _ _ _ ih => exact ih lt
  | gate _ _ op _ ih =>
    rw [ih (Nat.lt_of_lt_of_le lt (bounds op).1),stamp,if_pos lt]

theorem Stop.stillFirst (p : Stop b) {keep r} (first : First t b.past keep r) (lt : r < b.n) :
    First t p.hist keep r := by
  refine ⟨first.1,?_⟩
  intro x lo edge
  by_cases before : x < b.n
  · rw [stableStamp p.run lt,stableStamp p.run before]
    exact first.2 x lo ((noJoin p.run p.old p.track entering lt before).mp edge)
  · exact stampMono _ (by omega)

noncomputable def colour (t : Ty) (hist : List Event) (keep r : Nat) :=
  cutInk t hist keep (part t hist keep r)

theorem Stop.stillOdd (p : Stop b) {keep r} (lt : r < b.n) {y} (bound : BindsBefore b.n y) :
    flips (colour t p.hist keep r) y = flips (colour t b.past keep r) y := by
  refine unchangedCount (m:=0) ⟨?_,fun i h => by omega⟩ bound
  intro i hi
  change part t p.hist keep r i = part t b.past keep r i
  exact Bool.eq_iff_iff.mpr (by rw [part_on,part_on]; exact noJoin p.run p.old p.track entering lt hi)

def Count (p : Stop b) (keep r i : Nat) :=
  ∃ y, p.l[i]? = some (.inst y) ∧ sumBits (part t p.hist keep r) (route y) = true

theorem Stop.lateral (p : Stop b) {f} (lay : Layout t p.k p.hist f)
    {k u i j r} (dom : Domain d k u) (hx : LocalAt d k u i) (hy : LocalAt d k u j)
    (odd : Count p b.n r i) : Count p b.n r j := by
  obtain ⟨_,_,pick⟩ := dom.pick p.walk
  obtain ⟨q,loc,_⟩ := p.incidentBits (r:=r) lay pick (Nat.le_refl _) List.mem_cons_self
  obtain ⟨_,a,e,eq⟩ := loc i hx
  obtain ⟨y,e',on⟩ := odd
  cases e.symm.trans e'
  rw [eq] at on
  rw [on] at loc
  exact (loc j hy).2

/-- A particular old free slot has opposite colours. Both
    endpoints still carry the same external name. -/
structure Signal (b : Visit t d) (low keep r slot : Nat) (root : Site) : Prop where
  member : (low,keep) ∈ b.starts
  le : low ≤ b.j
  lt : r < b.n
  first : First t b.past keep r
  site : b.map r = root
  bare : ∃ y, low ≤ y ∧ full (b.s slot) = .ext y ∧ full (b.a slot) = .ext y
  odd : (flips (colour t b.past keep r) (b.s slot) ^^
    flips (colour t b.past keep r) (b.a slot)) = true

/-- Start with the actual operand and carry it down through the
    inherited slots. The two environments switch sides on every step. -/
theorem follow {x : Site} {u slot} (path : InScope x u slot)
    {a : Visit t x.ty} (p : Stop a) {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist a.n r) (lt : r < p.k) (odd : Count p a.n r x.pos) :
    ∃ c : Visit t u, Signal c a.j a.n r slot (f r) := by
  induction path with
  | fresh dom wire =>
    obtain ⟨_,_,pick⟩ := dom.pick p.walk
    cases p.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨_,y,e,fr,left,right⟩ := projected p.walk pick wire a.s
      obtain ⟨_,e',on⟩ := odd
      cases e.symm.trans e'
      refine ⟨p.child pick tree lay,List.mem_cons_self,Nat.le_add_right _ _,lt,first,rfl,?_,?_⟩
      · simp only [Stop.child,left,right]
        exact ⟨_,Nat.le_add_right _ _,fr,rfl⟩
      · simp only [Stop.child,left,right,flips,Bool.xor_false]
        exact (counted _ y).trans on
  | @pass _ _ _ slot _ dom ih =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨q⟩ := c.stop
    obtain ⟨g,gl,eq⟩ := q.extension
    obtain ⟨_,_,pick⟩ := dom.pick q.walk
    cases q.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨left,right⟩ := retained q.walk pick c.s (r:=slot)
      refine ⟨q.child pick tree gl,List.mem_cons_of_mem _ h.member,
        Nat.le_trans h.le (Nat.le_add_right _ _),Nat.lt_of_lt_of_le h.lt (history q.run).1,
        q.stillFirst h.first h.lt,(eq r h.lt).trans h.site,?_,?_⟩
      · obtain ⟨y,lo,ey,ey'⟩ := h.bare
        simp only [Stop.child,left,right]
        exact ⟨y,lo,ey',ey⟩
      · simp only [Stop.child,left,right]
        rw [Bool.xor_comm,q.stillOdd h.lt (c.slots _).1,q.stillOdd h.lt (c.slots _).2]
        exact h.odd

theorem Signal.younger {low keep r slot root k u j}
    (h : Signal b low keep r slot root) (p : Stop b)
    {f} (lay : Layout t p.k p.hist f)
    (dom : Domain d k u) (old : UsesSlot u (slot+(wires d k).length))
    (young : LocalAt d k u j) :
    Binder d j ∧ Count p keep r j := by
  obtain ⟨_,_,pick⟩ := dom.pick p.walk
  obtain ⟨q,loc,prev⟩ := p.incidentBits (r:=r) lay pick h.le (List.mem_cons_of_mem _ h.member)
  obtain ⟨y,lo,_,bare⟩ := h.bare
  have eq := prev slot old y lo bare
  change (flips (colour t p.hist keep r) (b.s slot) ^^ flips (colour t p.hist keep r) (b.a slot)) = q at eq
  rw [p.stillOdd h.lt (b.slots _).1,p.stillOdd h.lt (b.slots _).2,h.odd] at eq
  rw [← eq] at loc
  exact loc j young

theorem Stop.interval (p : Stop b) {keep r i} (bind : Binder d i)
    (count : Count p keep r i) :
    ∃ w, RangeList b.n p.k w ∧ sumBits (part t p.hist keep r) w = true ∧
      ∀ a c, sumBits (part t p.hist a c) w = true → Count p a c i := by
  obtain ⟨y,e,_,range,_⟩ := onlyHere p.walk p.times bind
  obtain ⟨_,e',on⟩ := count
  cases e.symm.trans e'
  exact ⟨_,range,on,fun _ _ hx => ⟨_,e,hx⟩⟩

/-- Transfer a witnessed length. Only the current pass is retained
    at its start. At a descent retain this suffix until the new local
    binder shares a child with the inherited variable, then refine. -/
theorem lengthAt {x : Site} {len} (path : Tall x len)
    {a : Visit t x.ty} (p : Stop a) {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist a.n r) (lt : r < p.k) (odd : Count p a.n r x.pos) :
    ∃ z, Tall (f r) z ∧ len ≤ z := by
  induction path generalizing f r with
  | one _ => exact ⟨_,.one (lay.bound r lt),Nat.le_refl _⟩
  | same horiz _ ih =>
    cases horiz with
    | share dom hx hy => exact ih p lay first lt (p.lateral lay dom hx hy odd)
  | down vert _ ih =>
    cases vert with
    | share scope dom use localAt =>
      obtain ⟨c,h⟩ := follow scope p lay first lt odd
      obtain ⟨q⟩ := c.stop
      obtain ⟨g,gl,back⟩ := q.extension
      obtain ⟨bind,count⟩ := h.younger q gl dom use localAt
      obtain ⟨w,range,on,atSlot⟩ := q.interval bind count
      obtain ⟨next,start,_,before,bit,more⟩ :=
        projectedStrict q.run q.forest gl (q.stillFirst h.first h.lt) h.lt range on
      obtain ⟨z,tall,le⟩ := ih q gl start before (atSlot _ _ bit)
      obtain ⟨z',long,strict⟩ := more _ tall
      rw [back r h.lt,h.site] at long
      exact ⟨_,long,by omega⟩

#print axioms follow
#print axioms lengthAt
end Cut17.Numbered.Shadow

````
