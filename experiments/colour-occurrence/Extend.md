# Extend both typings through every later pass

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Required

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

theorem eventBounds {t n m hist} (h : Forest t n m hist) {e : Event} (w : e ∈ hist) :
    Fits n m e.written e.tag ∧ e.finish ≤ n ∧ e.limit ≤ m := by
  induction h with
  | base => cases w
  | add prev born op ih =>
    obtain ⟨l,r⟩ := bounds op
    rcases List.mem_cons.mp w with rfl|older
    · exact ⟨enlargeFit (Cut17.Numbered.scope prev born) l r,Nat.le_refl _,Nat.le_refl _⟩
    · obtain ⟨a,b,c⟩ := ih older
      exact ⟨enlargeFit a l r,Nat.le_trans b l,Nat.le_trans c r⟩

theorem sameSegment {t n m hist keep p past u} (h : Forest t n m hist)
    (s : Segment keep p past hist) (v : Retain n m p u) : Segment keep u past hist := by
  intro front e back w le
  have mem : e ∈ hist := by rw [w]; simp
  obtain ⟨fit,j,k⟩ := eventBounds h mem
  obtain ⟨slots,sc,choices,birth⟩ := s front e back w le
  refine ⟨?_,sc,?_,?_⟩
  · intro i a b
    rw [v.1 _ (atBound fit.2.1 b),v.2 _ fit.1]
    exact slots i a b
  · intro i a b
    rw [v.1 _ (Nat.lt_of_lt_of_le b j),v.2 _ fit.1]
    exact choices i a b
  · intro i a b
    rw [v.2 _ (Nat.lt_of_lt_of_le b k),v.2 _ fit.1]
    exact birth i a b

theorem keepEarlier {n m k h p q r}
    (x : Retain n m p q) (y : Retain k h q r) (l : n ≤ k) (s : m ≤ h) :
    Retain n m p r :=
  ⟨fun i w => (y.1 i (Nat.lt_of_lt_of_le w l)).trans (x.1 i w),
   fun i w => (y.2 i (Nat.lt_of_lt_of_le w s)).trans (x.2 i w)⟩

theorem probeValid {c q s} {u : Colours s} (h : Valid c q u) (j d k) :
    Valid c q (reached u (startRack q u j d) k) := by
  induction d generalizing s j k with
  | var => exact h
  | arr _ _ _ ih =>
    cases k with
    | zero => exact h
    | succ => exact ih h _ _
  | all _ ih =>
    cases k with
    | zero => exact h
    | succ => exact ih (h.save (p:=.fresh q j) trivial rfl) _ _

abbrev Palette (t : Ty) (b : From) (ds : Dates) := Plan t b.prior ds → Ink
noncomputable def beginPalette (t : Ty) (b : From) (ds : Dates) : Palette t b ds :=
  fun a => a.anchor

variable {t : Ty} {b : From} {ds : Dates} {v s u l} {a : D v} {deck : Deck l}

def Prepared (ink : Palette t b ds) (n m : Nat) (past : List Event)
    (x : Tape a) (d : Ty) (q r : Region) (left : Colours s) (right : Colours u) :=
  ∀ plan, Coloured t past plan.keep (ink plan) ∧
    ∀ later, Retain n m (ink plan) later →
      let c := plan.use later
      Valid c q left ∧ Valid c r right ∧ Checked c x (instAt c q left d)

def Completed (first next : Palette t b ds) (n m k h : Nat) (past hist : List Event)
    (x : Tape a) (d : Ty) (j : Nat) (q r : Region)
    (left : Colours s) (right : Colours u) (y : Rack deck) (log : Pages) :=
  ∀ plan,
    Retain n m (first plan) (next plan) ∧
    Coloured t hist plan.keep (next plan) ∧ Segment plan.keep (next plan) past hist ∧
    ∀ later, Retain k h (next plan) later →
      let c := plan.use later
      Valid c q left ∧ Valid c r right ∧ Checked c x (instAt c q left d) ∧
      (∃ z, Carries c (startRack q left j d) (instAt c q left d) z ∧
        Carries c y (instAt c r right d) z) ∧
      ∀ e ∈ log, LegalEntry c e

theorem startPrepared {n m past j prior} (fr : Forest t n m past)
    (anc : Track (Born t past) a) (ages : Dated n j prior s u v)
    (sa : Safe s) (sb : Safe u) (d) (w : W v (at0 s d)) (r) :
    Prepared (beginPalette t ⟨⟨j,n⟩,m,past⟩ ((n,j)::prior)) n m past (prime a 0 [])
      d [] r (old (s:=s) []) (old (s:=u) r) := by
  intro plan
  refine ⟨cutValid fr plan.closed,?_⟩
  intro later ext
  let c := plan.use later
  have p := initial (c:=c) w fr anc (plan.safeOld ages) plan.wholeOnly (plan.oldInk fr ext) 0 []
  rw [at0,readOld] at p
  exact ⟨validOld sa c _,validOld sb c _,p⟩

theorem complete {n m past k h hist i o j d q r path idx}
    {p : Tape a} {left : Colours s} {right : Colours u} {y : Rack deck}
    {log : Pages} {z : Paint (at0 u d)} {first : Palette t b ds}
    (f : Forest t n m past) (anc : Track (Born t past) a)
    (trip : Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
      (startRack q left j d) (.ref idx path z) y log)
    (seen : ∀ c, paint c z = instAt c r right d)
    (ready : Prepared first n m past p d q r left right) :
    ∃ next : Palette t b ds,
      Completed first next n m k h past hist p d j q r left right y log := by
  have final := (runForest trip.restore f anc entering).1
  have le := Cut17.Numbered.history trip.restore
  have more := fun plan => propagate trip.restore f anc entering (ready plan).1
  let next : Palette t b ds := fun plan => Classical.choose (more plan)
  refine ⟨next,?_⟩
  intro plan
  obtain ⟨retain,col,seg⟩ := Classical.choose_spec (more plan)
  refine ⟨retain,col,seg,?_⟩
  intro later stay
  obtain ⟨ls,rs,yes⟩ := (ready plan).2 later (keepEarlier retain stay le.1 le.2.1)
  obtain ⟨goal,inputs⟩ := probesFit ls j d
  obtain ⟨⟨_,head,stack⟩,leg⟩ := trip.preserve yes inputs (sameSegment final seg stay)
  cases head
  rw [seen] at stack
  exact ⟨ls,rs,yes,⟨goal,inputs,stack⟩,leg⟩

theorem Completed.child {n m past k h hist j d q r}
    {p : Tape a} {left : Colours s} {right : Colours u} {y : Rack deck}
    {log : Pages} {first next : Palette t b ds}
    (done : Completed first next n m k h past hist p d j q r left right y log)
    (sa : Safe u) (fit : Fit (at0 u d) l)
    {i z g w v'} {lab : D v'} {arg : Tape lab} (atI : Picked y i arg)
    (slot : Pick (showEnv u) d (drop l) i z g w) :
    Prepared next k h hist arg z r q (reached right y i)
      (reached left (startRack q left j d) i) := by
  intro a
  obtain ⟨_,cl,_,all⟩ := done a
  refine ⟨cl,?_⟩
  intro later keep
  obtain ⟨ls,rs,_,⟨_,_,out⟩,_⟩ := all later keep
  obtain ⟨ok,child⟩ := childType sa fit slot atI rs out
  exact ⟨ok,probeValid ls _ _ _,child⟩

end Colour117
````
