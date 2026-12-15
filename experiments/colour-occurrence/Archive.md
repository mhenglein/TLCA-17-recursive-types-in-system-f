# Keep earlier gate, operand and number records intact

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Extend

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

variable {t : Ty} {b : From} {ds : Dates} {v s u l} {a : D v} {deck : Deck l}

structure Archive (ink : Palette t b ds) (n m : Nat) (past : List Event) (pages : Pages) : Prop where
  exactNumbers : Sequence b n m past pages
  stored : Written b.cut pages
  legal : ∀ plan later, Retain n m (ink plan) later →
    ∀ e ∈ pages, LegalEntry (plan.use later) e

structure OnEntry (ink : Palette t b ds) (n m : Nat) (past : List Event) (pages : Pages)
    (x : Tape a) (j : Nat) (left : Colours s) (right : Colours u) : Prop where
  arch : Archive ink n m past pages
  older : b.cut.name ≤ j
  body : InTape b.cut pages x
  leftEnv : InEnv b.cut pages left
  rightEnv : InEnv b.cut pages right

theorem openingBook {n j prior} (t) (m : Nat) (past : List Event)
    (ages : Dated n j prior s u v) (r) :
    OnEntry (beginPalette t ⟨⟨j,n⟩,m,past⟩ ((n,j)::prior)) n m past []
      (prime a 0 []) j (old (s:=s) []) (old (s:=u) r) :=
  ⟨⟨.start,.start,by simp⟩,Nat.le_refl _,bookPrime ages.start _ _,
    bookOld ages.left _,bookOld ages.right _⟩

theorem OnEntry.close {n m past k h hist i o j d q r path idx pages}
    {p : Tape a} {left : Colours s} {right : Colours u} {y : Rack deck}
    {log : Pages} {z : Paint (at0 u d)} {first next : Palette t b ds}
    (entry : OnEntry first n m past pages p j left right)
    (trip : Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
      (startRack q left j d) (.ref idx path z) y log)
    (out : Completed first next n m k h past hist p d j q r left right y log) :
    Archive next k h hist (log ++ pages) ∧ Account b.cut (log ++ pages) z ∧
      InRack b.cut (log ++ pages) y := by
  have seq := entry.arch.exactNumbers
  have endp := trip.sequence seq
  obtain ⟨stored,head,tail⟩ := trip.ledger seq.earlier.1 entry.arch.stored entry.body
    (bookStart entry.leftEnv q entry.older d)
  refine ⟨⟨endp,stored,?_⟩,head,tail⟩
  intro plan later keep e mem
  obtain ⟨r,_,_,all⟩ := out plan
  rcases List.mem_append.mp mem with fresh|previous
  · exact (all later keep).2.2.2.2 e fresh
  · have l := Cut17.Numbered.history trip.restore
    exact entry.arch.legal plan later (keepEarlier r keep l.1 l.2.1) e previous

theorem OnEntry.child {n m past k h hist j d q pages}
    {p : Tape a} {left : Colours s} {right : Colours u} {y : Rack deck}
    {log : Pages} {first next : Palette t b ds}
    (entry : OnEntry first n m past pages p j left right)
    (arch : Archive next k h hist (log ++ pages))
    (out : InRack b.cut (log ++ pages) y)
    {i v'} {lab : D v'} {arg : Tape lab} (atI : Picked y i arg) :
    OnEntry next k h hist (log ++ pages) arg (j+width d) (reached right y i)
      (reached left (startRack q left j d) i) := by
  have keep : pages ⊆ log ++ pages := fun _ m => List.mem_append_right log m
  have ext := entry.leftEnv.add keep
  exact ⟨arch,Nat.le_trans entry.older (Nat.le_add_right _ _),out.picked atI,
    reachedBook (entry.rightEnv.add keep) out _,reachedBook ext (bookStart ext _ entry.older _) _⟩

theorem Archive.received {ink : Palette t b ds} {n m hist pages}
    (h : Archive ink n m hist pages) {x} {p : Paint x} (seen : Account b.cut pages p)
    {i l} (e : projectLabel p = .later i l) :
    l = Cut17.Numbered.Shadow.route x ∧
    ∀ bit ∈ l, ∃ r ∈ pages, ∃ y, ∃ q : Paint y, Item.sent bit q ∈ r.items ∧
      ∀ plan, (ink plan).bit bit = (ink plan).gate r.event.tag.birth := by
  refine ⟨((exactRoute seen).mp e).2.2,?_⟩
  induction p generalizing l with
  | old _ a => cases a <;> cases e
  | fresh => cases e; simp
  | rx id ev line body ih =>
    rw [projectLabel] at e
    cases eq : projectLabel body <;> rw [eq] at e <;> cases e
    intro bit mem
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨r,yes,_,_,item⟩ := seen.2.1
      refine ⟨r,yes,_,body,item,?_⟩
      intro plan
      have leg := h.legal plan (ink plan) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ r yes
      exact (leg.2.2 _ item).1.trans leg.2.1.symm
    · exact ih seen.2.2 eq bit later
  | _ => cases e

end Colour117
````
