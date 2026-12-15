# Choose the comparison after the leaf, deck and history

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Path

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/-- The output deck, history, path, log and child positions are already
    fixed before choosing a component or either colouring. -/
def Comparison {t past cuts} (a : Plan t past cuts)
    (n m : Nat) (s u : FirstPass.Env) (d : Ty) (j : Nat)
    {l} {deck : Deck l} (y : Rack deck) (path : Region) (hist : List Event)
    (log : List Entry) :=
  ∃ ink goal, Retain n m a.anchor ink ∧ Coloured t hist a.keep ink ∧
    Segment a.keep ink past hist ∧
    let c := a.use ink
    let start := a.use a.anchor
    c.col path = start.col path ∧
    expand c (c.col path) (at0 u d) = expand start (start.col path) (at0 u d) ∧
    Carries c (startRack [] (old (s:=s) []) j d)
      (expand c (c.col []) (at0 s d)) goal ∧
    Result c path (at0 u d) y log goal

def SamePass {v n m past k h hist j s u d i o x Γ l}
    (t : Ty) (ds : Dates) (seed : D v) (deck : Deck l)
    (key : Nat) (path : Region) (out : Rack deck) (log : List Entry)
    (_run : Run (z:=.ref i (at0 u d)) n m past k h hist seed (entry s j d) (.ref o) deck)
    {ty} (_typed : Has j Γ x ty) : Prop :=
  Contributes Γ x i key ∧
  address seed 0 [] (key / Γ.length) = some ⟨i,o,at0 u d,path⟩ ∧
  Historical t past path ∧
  Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist
    (prime seed 0 []) (startRack [] (old (s:=s) []) j d)
    (.ref (.cut (key / Γ.length)) path (.old path (at0 u d))) out log ∧
  (∀ b z (a : D z), Selected deck b a → ∃ p : Tape a, Picked out b p) ∧
  ∀ a : Plan t past ((n,j)::ds), Comparison a n m s u d j out path hist log

theorem both {v n m past k h hist j s u d i o x Γ l t ds ty}
    {seed : D v} {deck : Deck l}
    (fr : Forest t n m past) (born : Track (Born t past) seed)
    (dates : Dated n j ds s u v) (safe : Safe s) (wt : W v (at0 s d))
    (typed : Has j Γ x ty) (unpack : Unpack (FirstPass.erase v) x)
    (decl : Γ[i]? = some ty) (raw : Conv x (.var i))
    (run : Run (z:=.ref i (at0 u d)) n m past k h hist seed (entry s j d) (.ref o) deck) :
    ∃ key path, ∃ out : Rack deck, ∃ log, SamePass t ds seed deck key path out log run typed := by
  obtain ⟨key,path,chosen,found,out,log,h⟩ := winner typed unpack decl raw run (old [])
  have prev := h.path born
  refine ⟨key,path,out,log,chosen,found,prev,h,fun _ _ _ sel => pick sel out,?_⟩
  intro a
  obtain ⟨ink,keep,now,steps⟩ := propagate run fr born entering (cutValid fr a.closed)
  let c := a.use ink
  have ok := initial (c:=c) wt fr born (a.safeOld dates) a.wholeOnly (a.oldInk fr keep) 0 []
  obtain ⟨goal,beginning⟩ := probesFit (validOld safe c []) j d
  have go : Carries c (startRack [] (old (s:=s) []) j d) (expand c (c.col []) (at0 s d)) goal := by
    rw [at0,readOld]
    exact beginning
  have under := (Shelf.read (dateRules n j ds) dates.right 0 d).2.1
  exact ⟨ink,goal,keep,now,steps,
    sameColour (a:=a.use a.anchor) (b:=c) fr prev keep,sameView fr a keep prev under,
    go,h.result ok go steps⟩

end Colour117
````
