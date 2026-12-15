# Preserve inherited labels without resetting at child passes

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Archive

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17

/- The two endpoint colours swap at every child. Neither the
   selected tape nor any alias is reset. The same palette is passed
   to *every* child. All choices of plan share the same tape. -/
mutual
inductive Walk (t : Ty) (b : From) (ds : Dates) : Palette t b ds → Ty →
    {s u : FirstPass.Env} → Region → Region → Colours s → Colours u →
    {v : FirstPass.V} → Nat → Nat → Nat → Nat → List Event → Pages →
    {a : D v} → Tape a → Incoming → Prop where
  | head {first next d s u v i j n m past pages k h hist l o x Γ ty key log q r idx path}
      {a : D v} {p : Tape a} {left : Colours s} {right : Colours u}
      {deck : Deck l} {y : Rack deck} {decl : Paint (at0 u d)} {target} :
      Forest t n m past → Track (Born t past) a → Stored (Below j) v → Safe u → Fit (at0 u d) l → Shape d j (drop l) →
      Has j Γ x ty → Unpack (FirstPass.erase v) x → Γ[i]? = some ty →
      Conv x (.var i) → Contributes Γ x i key →
      incoming p (key / Γ.length) = some target →
      (⟨i,o,at0 u d,idx,path,decl⟩ : Incoming) = target →
      OnEntry first n m past pages p j left right →
      Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
        (startRack q left j d) (.ref idx path decl) y log →
      Completed first next n m k h past hist p d j q r left right y log →
      Archive next k h hist (log ++ pages) → Account b.cut (log ++ pages) decl →
      InRack b.cut (log ++ pages) y →
      (∀ a, paint a decl = instAt a r right d) →
      (∀ i' c f w, Pick (showEnv u) d (drop l) i' c f w →
        Down t b ds next c r q (reached right y i') (reached left (startRack q left j d) i')
          (j+i') (j+width d) k h hist (log ++ pages) y i' (expected q left j d i' c)) →
      Walk t b ds first d q r left right i j n m past pages p target
inductive Down (t : Ty) (b : From) (ds : Dates) : Palette t b ds → Ty →
    {s u : FirstPass.Env} → Region → Region → Colours s → Colours u →
    Nat → Nat → Nat → Nat → List Event → Pages →
    {l : Fs} → {deck : Deck l} → Rack deck → Nat → Incoming → Prop where
  | atSlot {next d s u i j k h hist pages q r l v i' target} {a : D v}
      {left : Colours s} {right : Colours u} {deck : Deck l} {y : Rack deck}
      {p : Tape a} : Picked y i' p →
      Walk t b ds next d q r left right i j k h hist pages p target →
      Down t b ds next d q r left right i j k h hist pages y i' target
end

/-- At a child use the parent's particular fresh probe. At the
    original cut recover the position from the split conversion. -/
def FixedInput {v} {a : D v} (p : Tape a) (i j : Nat) (target : Incoming) :=
  (i < j ∧ Colour117.All (Need i target) p) ∨
  ∀ {x Γ key}, Unpack (FirstPass.erase v) x → Contributes Γ x i key →
    i < Γ.length → incoming p (key / Γ.length) = some target

theorem follow {t b ds localDates d s u v i j n m past pages q r}
    {first : Palette t b ds} {left : Colours s} {right : Colours u} {target : Incoming}
    {a : D v} {p : Tape a}
    (tree : Matched t d s u i j n m past localDates a)
    (age : Colour117.All (Older j) p)
    (known : FixedInput p i j target)
    (view : ∀ c, paint c target.decl = instAt c r right d)
    (valid : OnEntry first n m past pages p j left right)
    (good : Prepared first n m past p d q r left right)
    (fuel : Nat) (bound : sizeOf d < fuel) :
    Walk t b ds first d q r left right i j n m past pages p target := by
  induction fuel generalizing localDates d s u v i j n m past pages q r first target with
  | zero => omega
  | succ fuel ih =>
    cases tree with
    | @head _ _ _ _ _ _ _ _ _ _ k h hist l o x Γ ty key path oldLog _ deck oldOut
        fr alive ages _ _ safeU _ _ typed un declared eq run fit shape same children =>
      obtain ⟨head,out,log,trip⟩ := travel run p (startRack q left j d)
      cases head with
      | ref place here z =>
        let actual : Incoming := ⟨i,o,at0 u d,place,here,z⟩
        have lt := (List.getElem?_eq_some_iff.mp declared).choose
        have src := trip.atInput un same.1 lt
        have got : actual = target := by
          rcases known with ⟨lt,g⟩|source
          · exact alreadyGiven trip g lt
          · exact Option.some.inj (src.symm.trans (source un same.1 lt))
        have endType : ∀ c, paint c z = instAt c r right d := by
          intro c
          exact (congrArg (fun y : Incoming => paint c y.decl) got).trans (view c)
        obtain ⟨next,done⟩ := complete fr alive trip endType good
        obtain ⟨archive,account,onStack⟩ := valid.close trip done
        refine .head fr alive (ages.start.map fun _ x => x.1) safeU fit shape typed un declared eq same.1
          (src.trans (congrArg some got)) got valid trip done archive account onStack endType ?_
        intro pos c f w atPos
        have small := Tied.smaller atPos
        have width := (pickAgain atPos base).1
        cases children pos c f w atPos with
        | found raw child =>
          obtain ⟨arg,sel⟩ := pick raw.restore out
          obtain ⟨low,need⟩ := youngChild trip age sel atPos
          have v := valid.child (q:=q) (d:=d) archive onStack sel
          have g := done.child safeU fit sel atPos
          exact .atSlot sel (ih child low (Or.inl ⟨by omega,need⟩)
            (fun z => taggedRead z _ _ _ _) v g (by omega))

end Colour117
````
