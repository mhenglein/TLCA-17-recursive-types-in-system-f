import Parity
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

variable {t d : Ty} {b : Visit t d} {bits : Nat → Bool}

theorem positionOf {n hist f i j} (lay : Layout t n hist f)
    (h : Forward t hist 0 i j) : Inside (f i) (f j).ty ∨ (f j).ty = (f i).ty := by
  induction h with
  | refl => exact .inr rfl
  | step path _ edge le ih =>
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · have hor := lay.horizontal _ _ edge eq
      have same : ∀ {x y}, Horizontal x y → y.ty = x.ty := by intro x y e; cases e; rfl
      rw [same hor]
      exact ih
    exact .inl (forwardInside lay path (lay.vertical _ _ edge lt).owns)

def Zone (t : Ty) (x : Site) (n : Nat) (hist : List Event) (f : MapTo) (p : Ink) :=
  Region t hist f n n x p ∧
    ∀ i, i < n → p.bit i = true → Inside x (f i).ty ∨ (f i).ty = x.ty

def Active (x : Site) (b : Visit t d) :=
  ∃ ink, Coloured t b.past 0 ink ∧ Demand b ink ∧ Zone t x b.n b.past b.map ink

def Ready (parent : Option Site) (b : Visit t d) :=
  Based b ∧ ∀ x, parent = some x → Active x b

theorem enterOwned {x : Site} {u} (own : Owns x u) {a : Visit t x.ty} (base : Based a)
    (p : Stop a) {f} (lay : Layout t p.k p.hist f) (ok : ClosedBits t p.hist 0 bits)
    (hit : Hit p bits x.pos) {y} (zone : Zone t y p.k p.hist f (cutInk t p.hist 0 bits)) :
    ∃ c : Visit t u, Ready (some y) c := by
  induction own with
  | child dom localAt =>
    obtain ⟨_,_,pick⟩ := dom.pick p.walk
    cases p.kids _ _ _ _ pick with
    | atSlot _ tree =>
      obtain ⟨slot,wire,used⟩ := localAt
      obtain ⟨_,z,e,_,left,right⟩ := projected p.walk pick wire a.s
      obtain ⟨_,e',on⟩ := hit
      cases e.symm.trans e'
      refine ⟨_,childBased p pick tree lay base,?_⟩
      intro _ eq; cases eq
      refine ⟨_,cutValid p.forest ok,.inl ⟨slot,used,?_⟩,zone⟩
      simp only [Stop.child,left,right,flips,Bool.xor_false]
      exact (counted _ z).trans on
  | same eq _ ih =>
    cases eq with
    | share dom hx hy =>
      obtain ⟨low,le,mem⟩ := base
      exact ih ⟨low,le,mem⟩ p lay ok (across p lay ok le mem dom hx hy hit) zone

def Located (t : Ty) (par : Option Site) (y : Site) (early : Prop) :=
  match par with
  | none => Within y.ty t
  | some x => Inside x y.ty ∨ y.ty = x.ty ∧ early

/-- No identity of a component is carried across a skipped spine. -/
theorem advanceZone {x} (live : Active x b) (p : Stop b) :
    ∃ f ink, Layout t p.k p.hist f ∧ Coloured t p.hist 0 ink ∧
      (∀ i, i < p.k → ink.bit i = true → Located t (some x) (f i) (i < b.n)) ∧
      (∃ z, Transfers ink true d b.j b.a p.l z) ∧
      ∀ {u a g w v} {label : D v}, (pick : Pick (showEnv b.a) d (drop p.l) u a g w) →
        Selected p.deck u label →
        ∀ tree lay, Active x (p.child (label:=label) (f:=f) pick tree lay) := by
  obtain ⟨ink,col,want,area,old⟩ := live
  obtain ⟨next,stay,ok,since,walk,children⟩ := p.paint col want
  obtain ⟨f,lay,back,zone⟩ := extendRegion p.run p.old p.track entering b.lay area stay since
  have pos : ∀ i, i < p.k → next.bit i = true → Located t (some x) (f i) (i < b.n) := by
    intro i lt on
    by_cases early : i < b.n
    · rw [back i early]
      exact (old i early ((stay.1 i early).symm.trans on)).imp_right fun eq => ⟨eq,early⟩
    exact Or.inl (zone.born i (by omega) lt on)
  refine ⟨_,_,lay,ok,pos,walk,?_⟩
  intro _ _ _ _ _ _ pick sel tree l
  exact ⟨_,ok,.inr (children pick sel),⟨zone.gate,by simp only [Stop.child]; intros; omega⟩,
    fun i lt on => (pos i lt on : Inside x (f i).ty ∨ _).imp_right And.left⟩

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
        obtain ⟨_,_,lay,_,_,_,kids⟩ := advanceZone (ready.2 x rfl) p
        exact ih ⟨childBased p pick tree lay ready.1,fun _ eq => by cases eq; exact kids pick sel tree lay⟩

theorem chooseSite {parent x len} {a : Visit t (Site.ty x)} (ready : Ready parent a)
    (p : Stop a) (path : Tall x len) :
    ∃ y z, Within y.ty t ∧ Located t parent y (len < z) ∧ Tall y z ∧ len ≤ z ∧
      ∀ u, Owns x u → ∃ c : Visit t u, Ready (some y) c := by
  obtain ⟨arg,e,_,range,allOdd⟩ := onlyHere p.walk p.times path.bind
  obtain ⟨f,test,lay,ok,on,place⟩ :
      ∃ f test, Layout t p.k p.hist f ∧ ClosedBits t p.hist 0 test ∧
        sumBits test (route arg) = true ∧
        ∀ i, i < p.k → test i = true → Located t parent (f i) (i < a.n) := by
    cases parent with
    | none =>
      obtain ⟨_,lay,_⟩ := p.extension
      exact ⟨_,_,lay,constBits true,allOdd,fun i lt _ => lay.below i lt⟩
    | some x =>
      obtain ⟨_,_,lay,col,pos,⟨_,walk⟩,_⟩ := advanceZone (ready.2 x rfl) p
      obtain ⟨_,e',_,on⟩ := atBinder walk path.bind
      cases e.symm.trans e'
      exact ⟨_,_,lay,closedColour col,on,pos⟩
  obtain ⟨r,c,lt,yes,valid,odd,reach⟩ := pivot p.forest ok range on
  have hit : Hit p c x.pos := ⟨_,e,odd⟩
  obtain ⟨i,l,h,bit,k,tall,ge⟩ := highOfHit path p lay (narrow (Nat.zero_le _) valid) hit
  obtain ⟨z,big,le,strict⟩ := projectLength lay (reach i h bit) tall
  refine ⟨_,z,lay.below r lt,?_,big,Nat.le_trans ge le,fun u own => enterOwned own ready.1 p lay valid hit ?_⟩
  · have loc := place r lt yes
    cases parent with
    | none => exact loc
    | some y =>
      rcases loc with inside|⟨eq,early⟩
      · exact Or.inl inside
      have := stampLe p.hist r
      have := strictCut p.run l h
      exact Or.inr ⟨eq,Nat.lt_of_le_of_lt ge (strict (by omega))⟩
  · refine ⟨⟨?_,by intros; omega⟩,fun j hj bj => positionOf lay (reach j hj bj)⟩
    intro a g born active
    obtain ⟨_,_,other,eq,j,_,used,col⟩ := gateBit.mp active
    obtain ⟨rfl,rfl⟩ := uniqueBirth p.forest other born eq
    obtain ⟨slot,ix,free⟩ := incidenceAt used
    exact forwardInside lay (reach j (atBound (scope p.forest born).2.1 used) col)
      (incident (lay.scopeAt _ _ born slot j ix) free)

#print axioms chooseSite
end Cut17.Numbered.Shadow
