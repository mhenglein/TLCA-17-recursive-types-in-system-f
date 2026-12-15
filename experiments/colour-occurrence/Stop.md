# Synchronize with an externally supplied numbered answer

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Counted

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17 Cut17.Numbered.Shadow

theorem selectedUnique {l i x y} {deck : Deck l} {a : D x} {b : D y}
    (u : Selected deck i a) (v : Selected deck i b) :
    (⟨_,a⟩ : NumberedHead) = ⟨_,b⟩ := by
  induction u generalizing y with
  | here => cases v; rfl
  | arg _ ih | inst _ ih | up _ ih | down _ ih => cases v; apply ih; assumption

/-- A raw answer supplied by another proof indexes the conclusion.
    It chooses the final history, both clocks, reference tag and exact
    decoration of every child, without existentially replacing them. -/
def AtStop {t b ds v s u l} (first : Palette t b ds) (d : Ty) (q r : Region)
    (left : Colours s) (right : Colours u) (i j n m : Nat) (past : List Event) (pages : Pages)
    {a : D v} (p : Tape a) (target : Incoming) (k h : Nat) (hist : List Event)
    (o : Nat) (deck : Deck l) :=
  ∃ Γ x ty key idx path, ∃ z : Paint (at0 u d), ∃ y : Rack deck, ∃ log next,
    Has j Γ x ty ∧ Unpack (FirstPass.erase v) x ∧ Conv x (.var i) ∧
    Contributes Γ x i key ∧ incoming p (key / Γ.length) = some target ∧
    (⟨i,o,at0 u d,idx,path,z⟩ : Incoming) = target ∧
    Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
      (startRack q left j d) (.ref idx path z) y log ∧
    Completed first next n m k h past hist p d j q r left right y log ∧
    Archive next k h hist (log ++ pages) ∧ Account b.cut (log ++ pages) z ∧
    InRack b.cut (log ++ pages) y ∧
    (∀ pos, Binder d pos → WireAt next (log ++ pages) y q r j pos) ∧
    ∀ pos c f w, Pick (showEnv u) d (drop l) pos c f w →
      ∀ {child} (label : D child), Selected deck pos label →
        ∃ arg : Tape label, Picked y pos arg ∧
          Walk t b ds next c r q (reached right y pos)
            (reached left (startRack q left j d) pos)
            (j+pos) (j+width d) k h hist (log ++ pages) arg (expected q left j d pos c)

theorem synchronize {t b ds v s u l} {first : Palette t b ds} {d : Ty} {q r : Region}
    {left : Colours s} {right : Colours u} {i j n m : Nat} {past : List Event} {pages : Pages}
    {a : D v} {p : Tape a} {target : Incoming} {k h : Nat} {hist : List Event}
    {o : Nat} {deck : Deck l}
    (walk : Walk t b ds first d q r left right i j n m past pages p target)
    (given : Run (z:=.ref i (at0 u d)) n m past k h hist a (entry s j d) (.ref o) deck) :
    AtStop first d q r left right i j n m past pages p target k h hist o deck := by
  cases walk with
  | head _ _ low good fit sh wt un _ raw chosen lookup ref start trip done arch acct saved _ kids =>
    obtain ⟨rfl,rfl,rfl,head,stack⟩ := oneAnswer trip.restore given
    cases head
    cases stack
    refine ⟨_,_,_,_,_,_,_,_,_,_,wt,un,raw,chosen,lookup,ref,trip,done,arch,acct,saved,
      fun _ slot => wireAt low good fit sh start trip done slot,?_⟩
    intro pos c f w slot v label chosenByOther
    cases kids pos c f w slot with
    | atSlot pick next =>
      have eq := selectedUnique pick.restore chosenByOther
      cases eq
      exact ⟨_,pick,next⟩

end Colour117
````
