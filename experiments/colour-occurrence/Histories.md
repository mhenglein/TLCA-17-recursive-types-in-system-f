# Match two logs under a change of cut

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Rebase

namespace Colour117
open F17 FirstPass Cut17.Numbered R2Split R2Head

variable {c : Cut}

theorem Hop.rebase {v x l u} {a : D v} {b : Deck l} {e : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape e} {w : Rack d}
    (h : Hop k s t w) {new : Tape a} {args : Rack b}
    (g : ReTape c k new) (y : ReRack c s args) :
    ∃ p : Tape e, ∃ q : Rack d, Hop new args p q ∧ ReTape c t p ∧ ReRack c w q := by
  cases h with
  | fetch => cases new; exact ⟨_,_,.fetch,g.2 0 _,y⟩
  | app => cases new; exact ⟨_,_,.app,g,⟨g.1,fun _ _ => g.2 _ _⟩,y⟩
  | inst => cases new; exact ⟨_,_,.inst,g,g.1.read _ _ _ _,y⟩
  | gen => cases new; cases args; exact ⟨_,_,.gen,⟨g.1.save y.1,g.2⟩,y.2⟩
  | lam =>
    cases new
    cases args
    refine ⟨_,_,.lam,⟨g.1,?_⟩,y.2⟩
    rintro i (_|j)
    · exact y.1
    · exact g.2 i j

theorem Finish.rebase {l u r r'} {z : Deck l} {b : Deck u} {x : Rack z} {y : Rack b}
    (endp : Finish r x y) {new : Rack z} (q : ReRack c x new) :
    ∃ out : Rack b, Finish r' new out ∧ ReRack c y out := by
  cases endp with
  | keep => exact ⟨_,.keep,q⟩
  | up => exact ⟨_,.up,q⟩
  | down => exact ⟨_,.down,q⟩
  | cancel => cases new; exact ⟨_,.cancel,q⟩

theorem Aperture.rebase {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (op : Aperture ev path r d left right w pos n j x y m k log)
    {new : Rack z} (r' : Line) {v : Colours s} {p : Colours t}
    (lh : ReEnv c left v) (rh : ReEnv c right p) (q : ReRack c x new)
    (bound : c.choice ≤ n) :
    ∃ out : Rack b, ∃ log', Aperture ev path r' d v p w pos n j new out m k log' ∧
      ReRack c y out ∧ Pairs (ReItem c) log log' := by
  induction op with
  | stop e fin =>
    obtain ⟨out,a,b⟩ := fin.rebase (r':=r') q
    exact ⟨_,_,.stop e a,b,.cons (.tip (lh _) (rh _)) .nil⟩
  | arr ok _ ih =>
    cases new with
    | arg _ z =>
      obtain ⟨_,_,w,h,pairs⟩ := ih (new:=z) lh rh q.2 bound
      exact ⟨_,_,.arr ok w,⟨⟨rh,lh,q.1⟩,h⟩,.cons (.born rh lh) pairs⟩
  | all _ ih =>
    cases new with
    | inst x z =>
      obtain ⟨_,_,w,g,pairs⟩ := ih (new:=z) (lh.save (.rx bound q.1)) (rh.save q.1)
        q.2 (Nat.le.step bound)
      exact ⟨_,_,.all w,⟨.rx bound q.1,g⟩,.cons (.sent bound q.1) pairs⟩

theorem Trip.rebase {v l n m past z f j k hist}
    {a : D v} {b : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {q : Rack b} {x : Tape e} {y : Rack d} {log : Pages}
    (h : Trip n m past j k hist p q x y log) {new args}
    (left : ReTape c p new) (right : ReRack c q args) (bound : c.choice ≤ n) :
    ∃ x' : Tape e, ∃ y' : Rack d, ∃ log',
      Trip n m past j k hist new args x' y' log' ∧ ReTape c x x' ∧ ReRack c y y' ∧
      Pairs (ReEntry c) log log' := by
  induction h with
  | done e => exact ⟨_,_,_,.done e,left,right,.nil⟩
  | step w f mv e _ ih =>
    obtain ⟨p,q,h,r,s⟩ := e.rebase left right
    obtain ⟨_,_,_,t,v⟩ := ih r s bound
    exact ⟨_,_,_,.step w f mv h t,v⟩
  | gate w f op _ ih =>
    cases new with
    | gate r a b p =>
      obtain ⟨q,_,e,g,items⟩ := op.rebase r (v:=a) (p:=b) left.1 left.2.1 right bound
      obtain ⟨_,_,_,t,x,y,entries⟩ := ih (new:=p) left.2.2 g
        (Nat.le_trans bound (bounds op.restore).1)
      exact ⟨_,_,_,.gate w f e t,x,y,entries.endOne ⟨rfl,rfl,items⟩⟩


/-- A second, independently supplied marked answer must be the same
    lift as both constructions on the initial trip. One tracks use
    positions. The other tracks all type operands and every event. -/
theorem Trip.restarted {s u ds v d j l n m past z k h hist q}
    {a : D v} {e : D z} {deck : Deck l} {p : Tape a} {u₀ : Colours s}
    {x x' : Tape e} {y y' : Rack deck} {log log' : Pages}
    (age : Dated n j ds s u v) (last : terminalRef z)
    (first : Trip n m past k h hist p (startRack q u₀ j d) x y log)
    (other : Trip n m past k h hist (prime a 0 []) (startRack [] (old (s:=s) []) j d)
      x' y' log') :
    Zip (incoming p) x x' ∧ Zips (incoming p) y y' ∧
    ReTape ⟨j,n⟩ x x' ∧ ReRack ⟨j,n⟩ y y' ∧ Pairs (ReEntry ⟨j,n⟩) log log' := by
  obtain ⟨_,_,_,r,zf,za⟩ := first.resplit (compareRoot p) (compareArgs _ _ u₀ (old []) _ _)
  obtain ⟨_,_,_,head,stack,_⟩ := r.unique last other last
  cases head
  cases stack
  have rp := reInput (c:=⟨j,n⟩) age.start p 0 []
  have rq := reEntry (reEnv (c:=⟨j,n⟩) age.left u₀ []) q [] (Nat.le_refl j) d
  obtain ⟨_,_,_,s,rt,rr,pages⟩ := first.rebase rp rq (Nat.le_refl n)
  obtain ⟨_,_,_,head,stack,rfl⟩ := s.unique last other last
  cases head
  cases stack
  exact ⟨zf,za,rt,rr,pages⟩

end Colour117
````
