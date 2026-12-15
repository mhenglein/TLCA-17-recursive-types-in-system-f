# Continue and restart at the same selected child

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Histories

namespace Colour117
open F17 FirstPass Cut17.Numbered R2Split R2Head
open Cut17.Numbered.Shadow

theorem Picked.pair {l v k} {b : Deck l} {a : D v} {r r' : Rack b} {p p' : Tape a}
    {c : Cut} {f : Index} (u : Picked r k p) (w : Picked r' k p')
    (fields : ReRack c r r') (use : Zips f r r') : ReTape c p p' ∧ Zip f p p' := by
  induction u with
  | here => cases w; exact ⟨fields.1,use.1⟩
  | arg _ ih => cases w; exact ih (by assumption) fields.2 use.2
  | inst _ ih => cases w; exact ih (by assumption) fields.2 use
  | up _ ih | down _ ih => cases w; exact ih (by assumption) fields use

/-- Start both comparisons again *or* continue from an ancestor. The
    input and answer of the numbered machine are supplied by the caller.
    Logs on different cuts need not have the same colour labels. -/
def Joint {t b ds v s u l} (first : Palette t b ds) (d : Ty) (q r : Region)
    (left : Colours s) (right : Colours u) (i j n m : Nat) (past : List Event) (pages : Pages)
    {a : D v} (p : Tape a) (target : Incoming) (localDates : Dates)
    {k h hist o} {deck : Deck l}
    (run : Run (z:=.ref i (at0 u d)) n m past k h hist a (entry s j d) (.ref o) deck) :=
  ∃ Γ x ty key freshPath, ∃ typed : Has j Γ x ty, ∃ fresh : Rack deck, ∃ freshLog,
  ∃ idx path, ∃ z : Paint (at0 u d), ∃ y : Rack deck, ∃ log next,
    SamePass t localDates a deck key freshPath fresh freshLog run typed ∧
    Unpack (FirstPass.erase v) x ∧ Conv x (.var i) ∧ Points v i (key / Γ.length) ∧
    incoming p (key / Γ.length) = some target ∧
    (⟨i,o,at0 u d,idx,path,z⟩ : Incoming) = target ∧
    Trip (z:=.ref i (at0 u d)) (c:=.ref o) n m past k h hist p
      (startRack q left j d) (.ref idx path z) y log ∧
    Rebase ⟨j,n⟩ z (.old freshPath (at0 u d)) ∧ ReRack ⟨j,n⟩ y fresh ∧
    Zips (incoming p) y fresh ∧ Pairs (ReEntry ⟨j,n⟩) log freshLog ∧
    Completed first next n m k h past hist p d j q r left right y log ∧
    Archive next k h hist (log ++ pages) ∧
    (∀ pos, Binder d pos → WireAt next (log ++ pages) y q r j pos) ∧
    ∀ pos c f w, Pick (showEnv u) d (drop l) pos c f w →
      ∀ {child} (label : D child), Selected deck pos label →
        ∃ arg freshArg : Tape label, Picked y pos arg ∧ Picked fresh pos freshArg ∧
          ReTape ⟨j,n⟩ arg freshArg ∧ Zip (incoming p) arg freshArg ∧
          Matched t c (through u l pos) (through s (enter s j d) pos)
            (j+pos) (j+width d) k h hist ((n,j)::localDates) label ∧
          Walk t b ds next c r q (reached right y pos)
            (reached left (startRack q left j d) pos)
            (j+pos) (j+width d) k h hist (log ++ pages) arg (expected q left j d pos c)

theorem Walk.rejoin {t b ds v s u l} {first : Palette t b ds} {d : Ty} {q r : Region}
    {left : Colours s} {right : Colours u} {i j n m : Nat} {past : List Event} {pages : Pages}
    {a : D v} {p : Tape a} {target : Incoming} {k h : Nat} {hist : List Event}
    {o : Nat} {deck : Deck l} {localDates}
    (walk : Walk t b ds first d q r left right i j n m past pages p target)
    (tree : Matched t d s u i j n m past localDates a)
    (given : Run (z:=.ref i (at0 u d)) n m past k h hist a (entry s j d) (.ref o) deck) :
    Joint first d q r left right i j n m past pages p target localDates given := by
  cases tree with
  | head _ _ age _ _ _ _ _ typed unpack decl raw run _ _ same children =>
    obtain ⟨rfl,rfl,rfl,head,stack⟩ := oneAnswer run given
    cases head
    cases stack
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ref,tr,done,arch,_,_,wire,kids⟩ :=
      synchronize walk run
    have chosen := same.1
    have lt := (List.getElem?_eq_some_iff.mp decl).choose
    obtain ⟨lookup,args,seen,fields,logs⟩ := tr.restarted age (by trivial) same.2.2.2.1
    refine ⟨_,_,_,_,_,typed,_,_,_,_,_,_,_,_,same,unpack,raw,tr.invariant unpack chosen lt,
      ?_,ref,tr,seen,fields,args,logs,done,arch,wire,?_⟩
    · rw [← ref]
      exact lookup
    intro pos c f w atPos child label sel
    obtain ⟨arg,here,carry⟩ := kids _ _ _ _ atPos label sel
    cases children _ _ _ _ atPos with
    | found fresh childTree =>
      have eq := selectedUnique fresh.restore sel
      cases eq
      obtain ⟨ages,leaf⟩ := here.pair fresh fields args
      exact ⟨arg,_,here,fresh,ages,leaf,childTree,carry⟩


def Rooted (u v : Ty) (e d : Tm) :=
  let pos := leaves d + leaves e
  let b : From := ⟨⟨1,0⟩,1,[]⟩
  let first := beginPalette v b [(0,1)]
  ∃ o r, address (start u v e d) 0 [] pos = some ⟨0,o,at0 base u,r⟩ ∧
    Points (root u v e d) 0 pos ∧ Realized (root u v e d) 0 pos ∧
    ∃ k h hist l, ∃ deck : Deck l,
    Run (z:=.ref 0 (at0 base u)) 0 1 [] k h hist (start u v e d) (entry base 1 u)
      (.ref o) deck ∧
    ∀ {k' h' hist' l' tag} {other : Deck l'}
      (run : Run (z:=.ref 0 (at0 base u)) 0 1 [] k' h' hist' (start u v e d)
        (entry base 1 u) (.ref tag) other),
      Joint first u [] r (old (s:=base) []) (old (s:=base) r) 0 1 0 1 [] []
        (prime (start u v e d) 0 [])
        ⟨0,o,at0 base u,.cut pos,r,.old r (at0 base u)⟩ [] run

/-- No replay premise. The first run exists. Every supplied answer
    supports the two projections at once. The final two clauses of
    Joint at a child supply the inputs to Walk.rejoin again. -/
theorem fromRawJoint {u v : Ty} {e d : Tm} (ok : v.ok 0)
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) : Rooted u v e d := by
  have tree := fromEquation ok he hd raw
  obtain ⟨Γ,x,ty,key,o,r,wt,un,_,chosen,found,_,walk⟩ :=
    atCut tree (firstYoung u v e d)
  obtain ⟨fixed,real,_⟩ := rootPoint ok he hd raw
  have eq := (fixed un chosen.2.2.1).2 (freeBound chosen.1 wt.bound)
  rw [eq] at found walk
  refine ⟨o,r,found,fixed,real,?_⟩
  have other := walk
  cases other with
  | head _ _ _ _ _ _ _ _ _ _ _ _ ref _ trip _ _ _ _ _ _ =>
    have tag := congrArg Incoming.display ref
    simp only at tag
    cases tag
    exact ⟨_,_,_,_,_,trip.restore,fun given => walk.rejoin tree given⟩

theorem examples :
    Rooted Copied.U Nest.W Nest.e Nest.d ∧
    Rooted Copied.U Copied.V0 Copied.enc Copied.dec ∧
    Rooted Copied.U Copied.U Copied.long Copied.identity :=
  ⟨fromRawJoint Nest.scope Nest.encoded Nest.decoded Nest.raw,
   fromRawJoint Copied.scopedV Copied.encode Copied.decode Copied.inverse,
   fromRawJoint Copied.scopedU Copied.longType (.lam Copied.scopedU (.var rfl)) Copied.longOpen⟩

end Colour117
````
