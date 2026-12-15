# Follow both identical inherited uses to the actual receiver

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Joint

namespace Colour117.Nest
open F17 FirstPass Cut17.Numbered Copied
open Cut17.Numbered.Shadow.Check (left right)

def original : From := ⟨⟨1,0⟩,1,[]⟩

def Retold (before after : Pages) :=
  ∃ p q r s, before = [p] ∧ after = [q] ∧
    p.event = event ∧ p.id = 0 ∧ q.event = ev ∧ q.id = 1 ∧
    Item.sent 0 (.fresh r 1) ∈ p.items ∧
    Item.sent 1 (.all s (.arr (.rx 0 0 p.line (.fresh r 1)) (.idx 0))) ∈ q.items ∧
    ReEntry ⟨3,1⟩ q page

theorem exactBook {before after}
    (prior : Sequence original 1 2 [event] before)
    (stored : Written original.cut (after ++ before))
    (pair : Pairs (ReEntry ⟨3,1⟩) after [page]) : Retold before after := by
  have a := prior.listed.1
  have ids := prior.listed.2.1
  cases before with
  | nil => cases a
  | cons p rest =>
    cases rest with
    | cons => cases (List.cons.inj a).2
    | nil =>
      have eventP : p.event = event := (List.cons.inj a).1.symm
      have idP : p.id = 0 := (List.cons.inj ids).1
      cases pair with
      | @cons q _ _ _ link tail =>
        cases tail
        cases stored with
        | entry _ _ cite =>
          have items := link.2.2
          generalize eq : q.items = xs at items
          cases items with
          | cons item rest =>
            cases item with
            | @sent _ _ x _ _ same =>
              have mem : Item.sent 1 x ∈ q.items := by rw [eq]; exact List.mem_cons_self
              have acct : Account original.cut [p] x := cite _ mem
              cases same with
              | @all _ s _ _ _ body =>
                cases body with
                | arr lo hi =>
                  cases hi
                  cases lo with
                  | previous =>
                    rename_i w _ _
                    have seen : Account original.cut [p] w := acct.1
                    cases w with
                    | old => exact False.elim (Nat.not_lt_zero _ seen.2.1)
                    | rx id ev0 f v =>
                      obtain ⟨b,memP,evP,lineP,sentP⟩ := seen.2.1
                      have pb := List.mem_singleton.mp memP
                      subst b
                      subst ev0
                      subst f
                      cases v with
                      | old => exact False.elim (Nat.lt_irrefl 1 seen.2.2.1)
                      | fresh r _ =>
                        rw [idP] at mem
                        exact ⟨p,q,r,s,rfl,rfl,eventP,idP,link.2.1,link.1,sentP,mem,link⟩


def probe : Incoming := ⟨2,2,.ext 1,.probe,[],.fresh [] 1⟩

theorem bothSites (p : Tape markR) (h : Colour117.All (Need 2 probe) p) :
    incoming p 1 = some probe ∧ incoming p 2 = some probe := by
  cases p with
  | code _ _ r =>
    change Colour117.All (Need 2 probe) (r 0 0) at h
    change incoming (r 0 0) 1 = some probe ∧ incoming (r 0 0) 2 = some probe
    generalize g : r 0 0 = gate0 at h ⊢
    cases gate0 with
    | gate _ _ _ y =>
      cases y with
      | code _ _ a =>
        change incoming (a 1 0) 0 = some probe ∧ incoming (a 2 0) 0 = some probe
        have chk {p : Tape (v:=f) (.ref 2)} (ok : Colour117.All (Need 2 probe) p) :
            incoming p 0 = some probe := by
          cases p
          exact congrArg some (ok rfl)
        exact ⟨chk h.1.2,chk h.2⟩


/-- The two inherited labels are identical. Restarting on this very child
    splits them. In both readings the actual receiver is the SECOND copy.
    The private type still cites the old demand, with its actual sent name. -/
theorem sameTwo :
    ∃ arg : Tape markR, ∃ before after, ∃ ink : Palette W original [(0,1)],
      incoming arg 1 = some probe ∧ incoming arg 2 = some probe ∧
      incoming (prime markR 0 []) 1 = some (label 1) ∧
      incoming (prime markR 0 []) 2 = some (label 2) ∧
      Realized reply 2 2 ∧ Points reply 2 2 ∧ ¬Realized reply 2 1 ∧
      Archive ink 2 2 [ev,event] (after ++ before) ∧ Retold before after ∧
      ∃ l, ∃ deck : Deck l, ∃ y : Rack deck,
        Trip (z:=f) (c:=.ref 2) 1 2 [event] 2 2 [ev,event] arg
          (Rack.nil) (.ref .probe [] (.fresh [] 1)) y after := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,run,all⟩ := examples.1
  have atRoot := all run
  obtain ⟨rfl,rfl,rfl,eq⟩ := exactDeck run
  cases eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,prior,_,_,_,_,_,_,_,tr,_,_,_,_,_,arch,_,children⟩ := atRoot
  obtain ⟨arg,_,pick,_,_,_,tree,walk⟩ := children _ _ _ _ slot markR selected
  have need := (youngChild tr (firstYoung U W e d _) pick slot).2
  obtain ⟨one,two⟩ := bothSites arg need
  obtain ⟨_,_,⟨_,_,_,child,_⟩,_⟩ := saw
  obtain ⟨Γ,x,_,key,_,wt,_,_,_,_,_,_,after,nextInk,fresh,un,_,pts,_,ref,actual,_,_,_,eqLog,
    _,allPages,_⟩ := walk.rejoin tree child.restore
  obtain ⟨_,_,_,pageEq,hit⟩ := observed fresh.2.2.2.1
  have pos : key / Γ.length = 2 := Place.cut.inj (congrArg Incoming.place hit)
  have real : Realized reply 2 2 := ⟨x,Γ,key,un,freeBound fresh.1.1 wt.bound,fresh.1,pos⟩
  rw [pos] at pts
  rw [pageEq] at eqLog
  have ret := exactBook arch.exactNumbers allPages.stored eqLog
  change _ = probe at ref
  cases ref
  refine ⟨arg,prior ++ [],after,nextInk,one,two,rfl,rfl,real,pts,?_,allPages,ret,_,_,_,actual⟩
  intro first
  have bad : (1:Nat) = 2 := pts.fixed first
  cases bad

end Colour117.Nest
````
