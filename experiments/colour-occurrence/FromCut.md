# Start both comparisons at any actual cut

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Walk

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/-- Start once with a definite occurrence, its own region and the
    actual old declaration. This also quantifies over every later
    continuation below the cut. -/
def AtCut (t d : Ty) (s u : FirstPass.Env) {v} (i j n m : Nat)
    (past : List Event) (ds : Dates) (a : D v) :=
  let b : From := ⟨⟨j,n⟩,m,past⟩
  let comparisons := (n,j)::ds
  ∃ Γ x ty key o r, Has j Γ x ty ∧ Unpack (FirstPass.erase v) x ∧
    Conv x (.var i) ∧ Contributes Γ x i key ∧
    address a 0 [] (key / Γ.length) = some ⟨i,o,at0 u d,r⟩ ∧
    Historical t past r ∧
    let wanted : Incoming :=
      ⟨i,o,at0 u d,.cut (key / Γ.length),r,.old r (at0 u d)⟩
    Walk t b comparisons (beginPalette t b comparisons) d [] r
      (old (s:=s) []) (old (s:=u) r) i j n m past [] (prime a 0 []) wanted

theorem atCut {t d s u v i j n m past ds} {a : D v}
    (tree : Matched t d s u i j n m past ds a) (refs : Young a j) :
    AtCut t d s u i j n m past ds a := by
  have saved := tree
  cases tree with
  | @head _ _ _ _ _ _ _ _ _ _ k h hist l o x Γ ty key r log _ deck out
      fr live ages ss _ su _ wt typed unpack decl eq run _ _ same _ =>
    obtain ⟨chosen,addr,oldSites,trip,_⟩ := same
    refine ⟨Γ,x,ty,key,o,r,typed,unpack,eq,chosen,addr,oldSites,?_⟩
    apply follow saved (refs _) _ _ (openingBook t m past ages r)
      (startPrepared fr live ages ss su d wt r) (sizeOf d+1) (Nat.lt_succ_self _)
    · exact Or.inr fun u c h => trip.atInput u c h
    · intro c
      exact readOld c r u 0 d

/- Fresh comparisons can also start at any selected child. The
    child's actual seed is taken from the parent's numbered deck. -/
mutual
inductive Everywhere (t : Ty) : Ty → FirstPass.Env → FirstPass.Env →
    {v : FirstPass.V} → Nat → Nat → Nat → Nat → List Event → Dates → D v → Prop where
  | head {d s u v i j n m past ds k h hist l o x Γ ty key path log}
      {a : D v} {deck : Deck l} {out : Rack deck} :
      AtCut t d s u i j n m past ds a →
      (typed : Has j Γ x ty) → Conv x (.var i) →
      (run : Run (z:=.ref i (at0 u d)) n m past k h hist a (entry s j d) (.ref o) deck) →
      SamePass t ds a deck key path out log run typed →
      (∀ b c f w, Pick (showEnv u) d (drop l) b c f w →
        BelowHere t c (through u l b) (through s (enter s j d) b)
          (j+b) (j+width d) k h hist ((n,j)::ds) out b) →
      Everywhere t d s u i j n m past ds a
inductive BelowHere (t : Ty) : Ty → FirstPass.Env → FirstPass.Env →
    Nat → Nat → Nat → Nat → List Event → Dates → {l : Fs} → {deck : Deck l} →
      Rack deck → Nat → Prop where
  | found {c u s i j k h hist ds b l z} {a : D z} {deck : Deck l} {out : Rack deck}
      {p : Tape a} : Picked out b p → Everywhere t c u s i j k h hist ds a →
      BelowHere t c u s i j k h hist ds out b
end

theorem everywhere {t d s u v i j n m past ds} {seed : D v}
    (tree : Matched t d s u i j n m past ds seed) (young : Young seed j)
    (fuel : Nat) (bound : sizeOf d < fuel) : Everywhere t d s u i j n m past ds seed := by
  induction fuel generalizing d s u v i j n m past ds with
  | zero => omega
  | succ fuel ih =>
    have atStart := atCut tree young
    cases tree with
    | head _ _ _ _ _ _ _ _ typed _ _ eq run _ _ same kids =>
      refine .head atStart typed eq run same ?_
      intro pos c f w slot
      have small := Tied.smaller slot
      cases kids pos c f w slot with
      | found sel child =>
        obtain ⟨low,_⟩ := youngChild same.2.2.2.1 (young _) sel slot
        exact .found sel (ih child (olderAny low) (by omega))

theorem fromRawBoth {u v : Ty} {e d : Tm} (ok : v.ok 0)
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    Everywhere v u base base 0 1 0 1 [] [] (start u v e d) :=
  everywhere (fromEquation ok he hd raw) (firstYoung u v e d)
    (sizeOf u + 1) (Nat.lt_succ_self _)

end Colour117
````
