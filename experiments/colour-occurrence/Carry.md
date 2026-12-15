# Split the same marked input again without losing earlier labels

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Access

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

theorem zipHop {v x l u} {a : D v} {b : Deck l} {e : D x} {d : Deck u}
    {k : Tape a} {s : Rack b} {t : Tape e} {w : Rack d}
    (h : Hop k s t w) {f} {new : Tape a} {args : Rack b}
    (g : Zip f k new) (y : Zips f s args) :
    ∃ p : Tape e, ∃ q : Rack d, Hop new args p q ∧ Zip f t p ∧ Zips f w q := by
  cases h with
  | fetch => cases new; exact ⟨_,_,.fetch,g,y⟩
  | app => cases new; exact ⟨_,_,.app,g.1,g.2,y⟩
  | inst => cases new; exact ⟨_,_,.inst,g,y⟩
  | gen => cases new; cases args; exact ⟨_,_,.gen,g,y⟩
  | lam =>
    cases new
    cases args
    refine ⟨_,_,.lam,?_,y.2⟩
    simp only [Zip,onFree] at g ⊢
    apply onMap g
    intro l i
    cases i with
    | zero => exact fun _ => y.1
    | succ => exact id

theorem zipEnd {l u r r'} {z : Deck l} {b : Deck u} {x : Rack z} {y : Rack b}
    (endp : Finish r x y) {f} {new : Rack z} (q : Zips f x new) :
    ∃ out : Rack b, Finish r' new out ∧ Zips f y out := by
  cases endp with
  | keep => exact ⟨_,.keep,q⟩
  | up => exact ⟨_,.up,q⟩
  | down => exact ⟨_,.down,q⟩
  | cancel => cases new; exact ⟨_,.cancel,q⟩

theorem zipGate {ev path r d s t w pos n j l u m k} {z : Deck l} {b : Deck u}
    {x : Rack z} {y : Rack b} {left : Colours s} {right : Colours t} {log}
    (op : Aperture ev path r d left right w pos n j x y m k log)
    {f} {new : Rack z} (r' : Line) (v : Colours s) (p : Colours t) (q : Zips f x new) :
    ∃ out : Rack b, ∃ log',
    Aperture ev path r' d v p w pos n j new out m k log' ∧ Zips f y out := by
  induction op with
  | stop e fin =>
    obtain ⟨out,a,b⟩ := zipEnd (r':=r') fin q
    exact ⟨_,_,.stop e a,b⟩
  | arr ok _ ih =>
    cases new with
    | arg _ z =>
      obtain ⟨out,log',w,h⟩ := ih (new:=z) v p q.2
      exact ⟨_,_,.arr ok w,q.1,h⟩
  | all _ ih =>
    cases new with
    | inst x z =>
      obtain ⟨out,log',w,h⟩ := ih (new:=z) (save v (.rx _ ev r' x)) (save p x) q
      exact ⟨_,_,.all w,h⟩

theorem Trip.resplit {v l n m past z f j k hist}
    {a : D v} {b : Deck l} {e : D z} {d : Deck f}
    {p : Tape a} {q : Rack b} {x : Tape e} {y : Rack d} {log : List Entry}
    (h : Trip n m past j k hist p q x y log) {u new args}
    (left : Zip u p new) (right : Zips u q args) :
    ∃ x' : Tape e, ∃ y' : Rack d, ∃ log',
      Trip n m past j k hist new args x' y' log' ∧ Zip u x x' ∧ Zips u y y' := by
  induction h with
  | done e => exact ⟨_,_,_,.done e,left,right⟩
  | step w f mv e _ ih =>
    obtain ⟨p,q,h,r,s⟩ := zipHop e left right
    obtain ⟨_,_,_,t,v⟩ := ih r s
    exact ⟨_,_,_,.step w f mv h t,v⟩
  | gate w f op _ ih =>
    cases new with
    | gate r a b p =>
      obtain ⟨q,_,e,g⟩ := zipGate op r a b right
      obtain ⟨_,_,_,t,v⟩ := ih (new:=p) left g
      exact ⟨_,_,_,.gate w f e t,v⟩

/-- Use the same fresh split even when the input was already
    carrying choices and paths of an older comparison. -/
theorem Trip.atInput {v s l j d n m past k h hist i t o Γ x key place path q}
    {a : D v} {deck : Deck l} {p : Tape a} {u : Colours s} {decl : Paint t}
    {out : Rack deck} {log}
    (r : Trip (z:=.ref i t) (c:=.ref o) n m past k h hist
      p (startRack q u j d) (.ref place path decl) out log)
    (e : Unpack (FirstPass.erase v) x)
    (chosen : Contributes Γ x i key) (lt : i < Γ.length) :
    incoming p (key / Γ.length) = some ⟨i,o,t,place,path,decl⟩ := by
  obtain ⟨p',_,_,w,zip,_⟩ := r.resplit (compareRoot p) (compareArgs _ _ u (old []) _ _)
  cases p' with
  | ref atP _ _ =>
    obtain ⟨b,rfl,hit⟩ := identifies w _ _ (initialValue e a chosen.2.2.1)
    have pos : key / Γ.length = b := by
      rw [← hit]
      simp [row,Nat.add_mul_div_left _ _ (show 0 < Γ.length by omega),Nat.div_eq_of_lt lt]
    rw [pos]
    exact zip

end Colour117
````
