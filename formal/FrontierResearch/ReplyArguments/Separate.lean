import FrontierResearch.ReplyArguments.Inspect

/-! These comparisons apply to every passing environment on a hit.
In particular, the interpretation of the operation l' is unrestricted. -/
namespace F17.ReplyArguments
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Layered.Request
open Height (field node see)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open ReplyRange (const cc kc finConst arg)
open Layered (constant constClosed readAt)
open Tm

open Tags (val absEq)
open ReplyFinite (handler)

theorem silent {ζ : Env} (one : ζ 0 = codes.get 1) (s x) :
    prior (inspect x) ζ s = bot := by
  rw [prior,d,ReplyGrowth.body,call,val,val,val,val]
  change ap (ap (ap (ap (inspect x) (ζ 0)) _) _) _ = _
  rw [one,atOne,Tags.apBot,Tags.apBot,Tags.apBot]

theorem sameReader {ζ : Env} (one : ζ 0 = codes.get 1) {x y} (cx : Closed x) (cy : Closed y) (s) :
    val reader ζ (push (inspect x) s) = val reader ζ (push (inspect y) s) := by
  rw [reader,val,val]
  apply absEq
  intro t ct
  rw [val,val]
  apply absEq
  intro z _
  change child (inspect x) ζ s t z = child (inspect y) ζ s t z
  rw [childAt,childAt,silent one,silent one,firstMap ct cx cy cb]

theorem sameOther {ζ : Env} (one : ζ 0 = codes.get 1) (s x y) :
    val other ζ (push (inspect x) s) = val other ζ (push (inspect y) s) := by
  rw [other,val,val]
  apply absEq
  intro k _
  rw [← insert_zero k,Tags.upTm,← insert_zero k,Tags.upTm]
  exact (silent one s x).trans (silent one s y).symm

theorem sameResult {ζ : Env} (one : ζ 0 = codes.get 1) {x y} (cx : Closed x) (cy : Closed y) (s) :
    ap (val reply ζ s) (inspect x) = ap (val reply ζ s) (inspect y) := by
  rw [reply,arg _ _ _ _ (ic x),arg _ _ _ _ (ic y),body,val,val,val,val,
    sameReader one cx cy,sameOther one s x y]
  rfl

theorem different {ζ : Env} (one : ζ 0 = codes.get 1) (s) :
    val reply ζ s ≠ handler := by
  intro eq
  have p := sameResult one cb (cc (cp .ground)) s
  rw [eq] at p
  apply distinguish cb (cc (cp .ground)) _ p
  rw [Tags.apBot,kc cb]
  intro e
  have live : Tags.point .ground .ground := Ent.refl
  rw [← e] at live
  exact live

def test : Test reply where
  sample := ReplyFinite.sample
  typed := typed
  target := id
  fresh := Layered.notLarge
  different := fun _ one => different one _

theorem excludes {r} (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N make r :=
  noRule (f := P a) test hr

end F17.ReplyArguments
