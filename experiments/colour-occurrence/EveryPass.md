# Obtain the common decorated pass at every cut

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Both

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/- At every cut the split is computed afresh on the same branch.
    The branch stores its actual deck and the next input label. -/
mutual
inductive Matched (root : Ty) : Ty → FirstPass.Env → FirstPass.Env →
    {v : FirstPass.V} → Nat → Nat → Nat → Nat → List Event → Dates → D v → Prop where
  | head {d s u v i j n m past ds k h hist l o x Γ ty key path log}
      {a : D v} {deck : Deck l} {out : Rack deck} :
      Forest root n m past → Track (Born root past) a → Dated n j ds s u v →
      Safe s → Atomic s → Safe u → Atomic u → W v (at0 s d) →
      (typed : Has j Γ x ty) → Unpack (FirstPass.erase v) x → Γ[i]? = some ty →
      Conv x (.var i) →
      (run : Run (z:=.ref i (at0 u d)) n m past k h hist a (entry s j d) (.ref o) deck) →
      Fit (at0 u d) l → Shape d j (drop l) →
      SamePass root ds a deck key path out log run typed →
      (∀ b c f w, Pick (showEnv u) d (drop l) b c f w →
        NextMatched root c (through u l b) (through s (enter s j d) b)
          (j+b) (j+width d) k h hist ((n,j)::ds) out b) →
      Matched root d s u i j n m past ds a
inductive NextMatched (root : Ty) : Ty → FirstPass.Env → FirstPass.Env →
    Nat → Nat → Nat → Nat → List Event → Dates → {l : Fs} → {deck : Deck l} →
      Rack deck → Nat → Prop where
  | found {c u s i j k h hist ds b l z} {a : D z} {deck : Deck l} {out : Rack deck}
      {p : Tape a} : Picked out b p → Matched root c u s i j k h hist ds a →
      NextMatched root c u s i j k h hist ds out b
end

theorem allMatched {t d s u v i j n p Γ x b m past ds} {seed : D v}
    (tree : Tree d s u v i j n p Γ x b m past seed)
    (f : Forest t n m past) (alive : Track (Born t past) seed) (fresh : Dated n j ds s u v)
    (fuel : Nat) (bound : sizeOf d < fuel) : Matched t d s u i j n m past ds seed := by
  induction fuel generalizing d s u v i j n p Γ x b m past ds with
  | zero => omega
  | succ fuel ih =>
    cases tree with
    | @head _ _ _ _ _ _ _ _ _ _ _ k l _ _ _ _ _ _ _ h hist o _ deck ss as' st at' _ w
        typed unpack _ decl raw _ _ run fit sh _ _ _ _ _ _ _ _ _ kids =>
      obtain ⟨fo,_,stack⟩ := runForest run f alive entering
      obtain ⟨key,path,out,log,result⟩ := both f alive fresh ss w typed unpack decl raw run
      refine .head f alive fresh ss as' st at' w typed unpack decl raw run fit sh result ?_
      intro b c y z pickAt
      have small := Tied.smaller pickAt
      cases kids b c y z pickAt with
      | found sel _ _ _ _ child =>
        obtain ⟨p,atP⟩ := pick sel out
        exact .found atP (ih child fo (selection stack sel) (fresh.child run sel) (by omega))

theorem fromEquation {u v : Ty} {e d : Tm} (ok : v.ok 0)
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    Matched v u base base 0 1 0 1 [] [] (start u v e d) :=
  allMatched (fromRaw he hd raw (fun _ => false)) (.base ok) (originSeed u v e d)
    (beginDate u v e d) (sizeOf u + 1) (Nat.lt_succ_self _)

end Colour117
````
