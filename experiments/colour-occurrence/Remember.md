# Read the earlier choice inside the actual sent operand

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Nest

namespace Colour117.Nest
open F17 FirstPass Cut17.Numbered Copied
open Cut17.Numbered.Shadow.Check (left right g align)

section
variable {l i t k h hist o f idx path} {n m past} {z : Deck l} {b : Deck f}
  {col : Paint t} {out : Rack b} {args : Rack z} {log : Pages}

theorem next {v x u} {a : D v} {c : D x} {deck : Deck u} {p : Tape a} {e : Tape c}
    {after : Rack deck}
    (tr : Trip (z:=.ref i t) (c:=.ref o) n m past k h hist
      p args (.ref idx path col) out log) (op : Hop p args e after) :
    Trip (z:=.ref i t) (c:=.ref o) n m past k h hist e after (.ref idx path col) out log := by
  cases tr with
  | done => cases op
  | gate => cases op
  | step _ _ _ mv tail =>
    obtain ⟨u,v⟩ := moveUnique op mv
    cases u; cases v; exact tail

theorem more {a s u v f j first r lft rgt items} {tag : Tag} {ok : Aligned s u tag.slots}
    {c : D v} {deck : Deck f} {p : Tape c} {after : Rack deck}
    (tr : Trip (v:=.gate a s u v) (a:=.gate tag ok c) (z:=.ref i t) (c:=.ref o)
      n m past k h hist (.gate r lft rgt p) args (.ref idx path col) out log)
    (op : Aperture past.length tag.path r a (s:=s) (t:=u) lft rgt tag.slots 0 n j
      args after m first items) :
    let ev : Event := ⟨tag,a,s,u,n,j,m,first⟩
    ∃ rest, log = rest ++ [⟨past.length,ev,r,items⟩] ∧
    Trip (z:=.ref i t) (c:=.ref o) j first (ev::past) k h hist p after
      (.ref idx path col) out rest := by
  cases tr with
  | step _ f => cases f
  | gate _ _ mv tail =>
    obtain ⟨rfl,rfl,p,rfl⟩ := openUnique op mv
    cases p
    exact ⟨_,rfl,tail⟩

end

def line : Line := ⟨site,[],false,[]⟩
def previous := A.rx 0 (.ext 1)
def hidden := A.all (.arr previous (.idx 0))
def payload : Paint hidden := .all [] (.arr (.old [] previous) (.idx 0))
def ev : Event := ⟨g,K1,left,right,1,2,2,2⟩
def page : Entry := ⟨1,ev,line,[.sent 1 payload,.tip (.old [site] (.ext 1)) (.old [] previous)]⟩

theorem observed {i t k h hist o l idx path log} {col : Paint t}
    {b : Deck l} {y : Rack b}
    (tr : Trip (z:=.ref i t) (c:=.ref o) 1 2 [event] k h hist
      (prime markR 0 []) (startRack [] (old (s:=right) []) 3 (.var 0))
      (.ref idx path col) y log) :
    k = 2 ∧ h = 2 ∧ hist = [ev,event] ∧ log = [page] ∧
    (⟨i,o,t,idx,path,col⟩ : Incoming) = label 2 := by
  have p := next (next tr .inst) .fetch
  obtain ⟨rest,lg,r⟩ := more p (.all (.stop (.up (.done trivial)) .up))
  have s := next (next (next (next (next r .gen) .app) .app) .lam) .lam
  have u := next (next s .fetch) .fetch
  cases u with
  | done => exact ⟨rfl,rfl,rfl,lg,rfl⟩
  | step _ m => cases m


def cut : From := ⟨⟨3,1⟩,2,[event]⟩
def dates : Dates := [(1,3),(0,1)]
abbrev Colors := Palette W cut dates
abbrev Choices := Plan W [event] dates

/-- The output log is pinned before the three tests on the palette. -/
def Saw (ink : Colors) :=
  (∃ Γ x key, R2Split.Unpack (FirstPass.erase reply) x ∧
    Contributes Γ x 2 key ∧ key / Γ.length = 2) ∧
  (∃ l, ∃ deck : Deck l, ∃ y : Rack deck,
    Trip (z:=f) (c:=.ref 2) 1 2 [event] 2 2 [ev,event]
      (prime markR 0 []) (startRack [] (old (s:=right) []) 3 (.var 0))
      (.ref (.cut 2) [site] (.old [site] (.ext 1))) y [page] ∧
    Completed (beginPalette W cut dates) ink 1 2 2 2 [event] [ev,event]
      (prime markR 0 []) (.var 0) 3 [] [site] (old (s:=right) []) (old (s:=left) [site]) y [page]) ∧
  Archive ink 2 2 [ev,event] [page]

theorem saw : ∃ ink, Saw ink := by
  obtain ⟨Γ,x,t,key,o,r,_,un,_,w,_,_,walk⟩ := here
  cases walk with
  | head _ _ _ _ _ _ _ _ _ _ _ _ pinned _ trip done arch _ _ _ _ =>
    obtain ⟨rfl,rfl,rfl,rfl,eq⟩ := observed trip
    have forced := pinned.symm.trans eq
    have pos : key / Γ.length = 2 := Place.cut.inj (congrArg Incoming.place forced)
    have loc : r = [site] := congrArg Incoming.source forced
    subst r
    cases eq
    exact ⟨_,⟨_,_,_,un,w,pos⟩,⟨_,_,_,trip,done⟩,arch⟩


theorem Saw.bits {ink : Colors} (h : Saw ink) (p : Choices) :
    (ink p).bit 0 = p.bits 0 ∧ (ink p).bit 1 = (ink p).gate 1 ∧
    (p.keep = 0 → (ink p).gate 1 = p.bits 0) := by
  obtain ⟨_,_,_,_,done⟩ := h.2.1
  obtain ⟨save,_,seg,_⟩ := done p
  have old : (ink p).bit 0 = p.bits 0 := save.1 0 (Nat.lt_succ_self 0)
  have now := seg [] ev [event] rfl (Nat.le_refl _)
  exact ⟨old,now.2.2.1 1 (Nat.le_refl _) (Nat.lt_succ_self _),fun eq =>
    (now.1 0 (Nat.le_of_eq eq) ⟨Nat.le_refl 1,rfl⟩).symm.trans old⟩

def Inside (c : Scheme) (b : Bool) :=
  let u := K.all false (.arr (.old 1 b) (.idx 0))
  paint c payload = u ∧ paint c (.rx 1 1 line payload) = u ∧
  paint c (.old [site] (.ext 1)) = .old 1 b ∧
  paint c (.old [] previous) = .old 1 b

theorem insideOn {ink : Colors} (h : Saw ink) (p : Choices)
    (kept : p.keep = 0) (split : p.split ≤ 1) (on : p.bits 0 = true) :
    (ink p).bit 1 = true ∧ Inside (p.use (ink p)) true := by
  obtain ⟨before,after,gate⟩ := h.bits p
  refine ⟨after.trans ((gate kept).trans on),?_⟩
  simp [Inside,payload,previous,paint,expand,Scheme.oldBit,Scheme.col,
    Scheme.hue,Scheme.mark,Plan.use,K.move,site,g,kept,split,gate kept,before,on]

theorem insideOff (ink : Colors) (p : Choices) (split : 1 < p.split) :
    Inside (p.use (ink p)) false := by
  simp [Inside,payload,previous,paint,expand,Scheme.col,Scheme.hue,Scheme.mark,
    Plan.use,K.move,Nat.not_le_of_lt split]

noncomputable def whole : Choices := Plan.whole 0
noncomputable def kept : Choices := Plan.suffix (0,1) (by simp [dates]) 0
noncomputable def omitted : Choices := Plan.suffix (1,3) (by simp [dates]) 1

/-- Both comparisons read the same sent field in a single actual entry.
    In the whole comparison the new bit is on. It must act on the
    compound as a whole, leaving its old, also on, interior untouched. -/
theorem privateReturn :
    ∃ ink : Colors, Saw ink ∧
      (whole.use (ink whole)).bit 1 = true ∧
      Inside (whole.use (ink whole)) true ∧
      (kept.use (ink kept)).bit 1 = false ∧
      Inside (kept.use (ink kept)) true ∧ Inside (omitted.use (ink omitted)) false := by
  obtain ⟨ink,yes⟩ := saw
  have on : component W [event] 0 0 0 = true := componentOn.mpr (.self (Nat.le_refl _))
  obtain ⟨bit,full⟩ := insideOn yes whole rfl (Nat.zero_le _) on
  refine ⟨ink,yes,?_,full,rfl,(insideOn yes kept rfl (Nat.le_refl _) on).2,
    insideOff ink omitted (by change 1 < 3; decide)⟩
  change (true && (ink whole).bit 1) = true
  exact congrArg (fun x => true && x) bit

end Colour117.Nest
````
