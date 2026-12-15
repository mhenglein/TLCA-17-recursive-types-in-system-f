# cert/Paint.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Length
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

variable {t d : Ty} {b : Visit t d}

/-- Either the immediate owned child exhibits a free slot of
    opposite colour, or an earlier pass already forced the side
    of this particular argument on the common stack. -/
def Demand (b : Visit t d) (ink : Ink) :=
  Differ b ink ∨ ∃ q, Side ink (Old b.j) (Earlier b.j (Expect b.i q)) b.seed (q ^^ true)

theorem cancelSide {a b c : Bool} (h : ((a ^^ b) ^^ c) = a) : b = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | cases h

theorem Stop.paint (p : Stop b) {ink}
    (col : Coloured t b.past 0 ink) (want : Demand b ink) :
    ∃ next, Retain b.n b.m ink next ∧ Coloured t p.hist 0 next ∧ Since next b.past p.hist ∧
      (∃ z, Transfers next true d b.j b.a p.l z) ∧
      ∀ {u a g w x} {label : D x}, Pick (showEnv b.a) d (drop p.l) u a g w →
        Selected p.deck u label →
        ∃ q, Side next (Old (b.j+width d)) (Earlier (b.j+width d) (Expect (b.j+u) q)) label (q ^^ true) := by
  obtain ⟨q,R,side,force⟩ :
      ∃ q R, Side ink (Old b.j) (Earlier b.j R) b.seed q ∧
        (∀ c, R b.i p.occ (q ^^ c) → (∀ r, UsesSlot d r →
          Endpoint ink c b.n (b.s r) (b.a r)) → c = true) := by
    rcases want with ⟨r,used,on⟩|⟨q,side⟩
    · refine ⟨_,_,p.early ink false,?_⟩
      intro c _ slots
      exact (slots r used (b.slots r).1 (b.slots r).2).symm.trans on
    · exact ⟨_,_,side,fun _ eq _ => (cancelSide (eq rfl)).symm⟩
  obtain ⟨next,keep,ok,since,eq,⟨z,walk,tipEq⟩,sub⟩ := p.paints _ _ _ col side
  have yes : change next b.past p.hist = true := by
    apply force _ eq
    apply slotsOf (P:=Endpoint ink _ b.n) walk
    · intro left right
      rw [← unchangedCount keep left,← unchangedCount keep right,Bool.xor_comm]
      exact tipEq
    · intro k u g w pick
      cases p.kids _ _ _ _ pick with
      | atSlot sel child =>
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ans,_,ends⟩ :=
          simultaneous child ok (sub pick sel).2 (sizeOf u+1) (Nat.lt_succ_self _)
        have same := cancelSide (ans rfl)
        intro r used left right
        have le := (history p.run).1
        have h := ends r used (fun x e => Nat.lt_of_lt_of_le (right x e) le)
          (fun x e => Nat.lt_of_lt_of_le (left x e) le)
        rw [unchangedCount keep right,unchangedCount keep left,← same,Bool.xor_comm] at h
        exact h
  rw [yes] at walk
  refine ⟨_,keep,ok,since,⟨_,walk⟩,?_⟩
  intro _ _ _ _ _ _ pick sel
  have side' := (sub pick sel).2
  rw [yes] at side'
  exact ⟨_,side'⟩

/-- Keep the same earlier full component over any skipped domains.
    Equality of gate bits before the cut is not needed for nextRoot. -/
def Anchor (t : Ty) (x : Site) (limit n : Nat) (hist : List Event) (f : MapTo) (ink : Ink) :=
  ∃ r cut past, ∃ map : MapTo, cut ≤ limit ∧ r < cut ∧ map r = x ∧ f r = x ∧ First t hist 0 r ∧
    Region t hist f n cut x ink ∧ Retain cut 0 (colour t past 0 r) ink ∧
    ∃ more, hist = more ++ past

def Active (x : Site) (b : Visit t d) :=
  ∃ ink, Coloured t b.past 0 ink ∧ Demand b ink ∧ Anchor t x b.n b.n b.past b.map ink

theorem startActive {x : Site} {u} (own : Owns x u) {a : Visit t x.ty} (base : Based a)
    (p : Stop a) {f r} (lay : Layout t p.k p.hist f)
    (first : First t p.hist 0 r) (lt : r < p.k) (odd : Count p 0 r x.pos) :
    ∃ c : Visit t u, Based c ∧ Active (f r) c := by
  obtain ⟨c,ok,n,_,hist,map,diff⟩ := ownedVisit own base p lay odd
  refine ⟨c,ok,colour t p.hist 0 r,?_,.inl diff,?_⟩
  · rw [hist]; exact cutValid p.forest (closedPart _ _ _ _)
  · rw [n,hist,map]
    exact ⟨r,p.k,p.hist,f,Nat.le_refl _,lt,rfl,rfl,first,initialRegion p.forest lay first,
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩,[],rfl⟩

theorem liftActive {x} (live : Active x b) (p : Stop b) :
    ∃ f ink, Layout t p.k p.hist f ∧ Anchor t x b.n p.k p.hist f ink ∧
      Coloured t p.hist 0 ink ∧ (∃ z, Transfers ink true d b.j b.a p.l z) ∧
      ∀ {u a g w v} {label : D v}, Pick (showEnv b.a) d (drop p.l) u a g w →
        Selected p.deck u label →
        ∃ q, Side ink (Old (b.j+width d)) (Earlier (b.j+width d) (Expect (b.j+u) q)) label (q ^^ true) := by
  obtain ⟨ink,col,want,r,cut,past,map,le,old,start,here,first,area,keep,_,eq⟩ := live
  obtain ⟨next,stay,ok,since,walk,children⟩ := p.paint col want
  obtain ⟨f,lay,back,zone⟩ := extendRegion p.run p.old p.track entering b.lay area stay since
  obtain ⟨_,_,more,eq'⟩ := history p.run
  refine ⟨f,next,lay,?_,ok,walk,children⟩
  refine ⟨r,cut,past,map,by omega,old,start,(back r (by omega)).trans here,
    p.stillFirst first (by omega),zone,⟨?_,fun _ h => by omega⟩,?_⟩
  · exact fun i hi => (stay.1 _ (by omega)).trans (keep.1 i hi)
  · rw [eq',eq,← List.append_assoc]
    exact ⟨_,rfl⟩

def Ready (parent : Option Site) (b : Visit t d) :=
  Based b ∧ ∀ x, parent = some x → Active x b

theorem belowReady {parent u} (sub : Within u d) (ready : Ready parent b) :
    ∃ c : Visit t u, Ready parent c := by
  induction sub with
  | self => exact ⟨_,ready⟩
  | step dom _ ih =>
    obtain ⟨p⟩ := b.stop
    obtain ⟨_,_,pick⟩ := dom.pick p.walk
    cases p.kids _ _ _ _ pick with
    | atSlot sel tree =>
      cases parent with
      | none =>
        obtain ⟨_,lay,_⟩ := p.extension
        exact ih ⟨childBased p pick tree lay ready.1,fun _ eq => by cases eq⟩
      | some x =>
        obtain ⟨_,_,lay,anchor,col,_,kids⟩ := liftActive (ready.2 x rfl) p
        refine ih ⟨childBased p pick tree lay ready.1,?_⟩
        intro y eq
        cases eq
        obtain ⟨r,cut,pa,m,le,rest⟩ := anchor
        exact ⟨_,col,.inr (kids pick sel),r,cut,pa,m,Nat.le_trans le (history p.run).1,rest⟩

def Located (t : Ty) (parent : Option Site) (y : Site) (early : Prop) :=
  match parent with
  | none => Within y.ty t
  | some x => Inside x y.ty ∨ y = x ∧ early

/-- The selected component is either rooted inside the parent's
    written child, or is that very parent, strictly before this pass. -/
theorem selectRoot {parent} (ready : Ready parent b) (p : Stop b) {i} (atI : Binder d i) :
    ∃ f r, Layout t p.k p.hist f ∧ First t p.hist 0 r ∧ r < p.k ∧
      Count p 0 r i ∧ Located t parent (f r) (r < b.n) := by
  obtain ⟨y,e,_,range,allOdd⟩ := onlyHere p.walk p.times atI
  cases parent with
  | none =>
    obtain ⟨f,lay,_⟩ := p.extension
    obtain ⟨x,mem,_,on⟩ := findPart (t:=t) (hist:=p.hist) (keep:=0) (constBits true) allOdd
    obtain ⟨r,first,edge,le⟩ := rootOf t p.hist (Nat.zero_le x)
    have lt := Nat.lt_of_le_of_lt le (countedRange range mem).2
    rw [← sameBits edge] at on
    exact ⟨_,_,lay,first,lt,⟨_,e,on⟩,lay.below _ lt⟩
  | some x =>
    obtain ⟨f,ink,lay,anchor,col,⟨_,walk⟩,_⟩ := liftActive (ready.2 x rfl) p
    obtain ⟨_,e',_,odd⟩ := atBinder walk atI
    cases e.symm.trans e'
    obtain ⟨v,mem,pos,on⟩ := findPart (closedColour col) odd
    obtain ⟨r,cut,past,map,le,old,start,here,first,area,stay,sub⟩ := anchor
    rw [← start] at area
    rcases nextRoot area col stay sub pos (countedRange range mem).2 with conn|fresh
    · rw [← sameBits conn] at on
      have lt := Nat.lt_of_lt_of_le old le
      exact ⟨f,r,lay,first,Nat.lt_of_lt_of_le lt (history p.run).1,⟨_,e,on⟩,Or.inr ⟨here,lt⟩⟩
    · obtain ⟨s,min,conn,_,lt,inside⟩ := fresh
      rw [← sameBits conn] at on
      rw [start] at inside
      exact ⟨f,s,lay,min,lt,⟨_,e,on⟩,Or.inl inside⟩

#print axioms Stop.paint
#print axioms belowReady
#print axioms selectRoot
end Cut17.Numbered.Shadow

````
