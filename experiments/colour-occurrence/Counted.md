# Calculate transmitted colours from the carried aliases

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import FreshSource

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

open Cut17.Numbered.Shadow

/-- Compute the bit by reading the alias entries. A reception number
    is counted even when its assigned bit is false. -/
theorem throughList {b : Cut} {c : Scheme} {book : Pages} {q : Region}
    {j a i l} {x : Paint a} (active : Account b book x)
    (orig : Originates j q x) (le : j ≤ i)
    (law : ∀ e ∈ book, LegalEntry c e) (tag : projectLabel x = .later i l) :
    paint c x = .fresh i (c.hue q ^^ sumBits c.bit l) := by
  induction x generalizing l with
  | old r a => cases a <;> cases tag
  | fresh r name =>
    cases tag
    have eq := orig le
    subst r
    simp [paint,sumBits]
  | rx number ev r x ih =>
    rw [projectLabel] at tag
    cases a : projectLabel x <;> rw [a] at tag <;> cases tag
    obtain ⟨e,w,_,line,record⟩ := active.2.1
    have bit := ((law e w).2.2 _ record).1
    rw [line] at bit
    have same : c.flip r = c.bit number := by rw [Scheme.flip,Scheme.bit,bit]
    rw [paint,same,ih active.2.2 orig a]
    simp only [K.move,sumBits,List.foldr_cons]
    congr 1
    rw [Bool.xor_assoc,Bool.xor_comm _ (c.bit number)]
  | _ => cases tag

theorem validBit {b c book q j a i} {x : Paint a} {r : Region}
    (acct : Account b book x) (origin : Originates j q x) (le : j ≤ i)
    (law : ∀ e ∈ book, LegalEntry c e)
    (legal : K.allow (c.hue r) (paint c x))
    (tag : projectLabel x = .later i (route a)) :
    paint c x = .fresh i (c.hue r) ∧ (c.hue q ^^ sumBits c.bit (route a)) = c.hue r := by
  have h := throughList acct origin le law tag
  rw [h] at legal
  change (c.hue q ^^ sumBits c.bit (route a)) = c.hue r at legal
  exact ⟨by rw [h,legal],legal⟩

/-- One concrete type field in the output rack serves *every*
    comparison, and its alias list is the lead's literal route. -/
def WireAt {t b ds} (ink : Palette t b ds) (book : Pages)
    {l} {deck : Deck l} (y : Rack deck) (q r : Region) (j i : Nat) :=
  ∃ a, ∃ x : Paint a, Supplied y i x ∧ l[i]? = some (.inst a) ∧ full a = .ext (j+i) ∧
    Account b.cut book x ∧ projectLabel x = .later (j+i) (route a) ∧
    ∀ plan : Plan t b.prior ds,
      let c := plan.use (ink plan)
      paint c x = .fresh (j+i) (c.hue r) ∧
      (c.hue q ^^ sumBits c.bit (route a)) = c.hue r

theorem wireAt {t b ds n m past k h hist i o j d q r path idx pages s u l v}
    {a : D v} {deck : Deck l}
    {p : Tape a} {left : Colours s} {right : Colours u} {y : Rack deck}
    {log : Pages} {z : Paint (at0 u d)} {first next : Palette t b ds}
    (low : Stored (Below j) v)
    (good : Safe u) (fit : Fit (at0 u d) l) (sh : Shape d j (drop l))
    (start : OnEntry first n m past pages p j left right)
    (trip : Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
      (startRack q left j d) (.ref idx path z) y log)
    (done : Completed first next n m k h past hist p d j q r left right y log)
    {pos} (bind : Binder d pos) : WireAt next (log ++ pages) y q r j pos := by
  obtain ⟨arch,_,stack⟩ := start.close trip done
  obtain ⟨a,x,w,fr⟩ := atWritten good fit sh bind y
  have acct := w.record stack
  have orig := w.source (trip.source (startLow low p) (entrySource (q:=q) (j:=j) left _ _))
  have le : j ≤ j+pos := Nat.le_add_right _ _
  have tag := (exactRoute acct).mpr ⟨fr,Nat.le_trans start.older le,rfl⟩
  refine ⟨a,x,w,w.lookup,fr,acct,tag,?_⟩
  intro plan
  have keep : Retain k h (next plan) (next plan) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨_,rs,_,⟨_,_,out⟩,_⟩ := (done plan).2.2.2 _ keep
  exact validBit acct orig le (arch.legal plan _ keep) (w.allowed bind rs out) tag

end Colour117
````
