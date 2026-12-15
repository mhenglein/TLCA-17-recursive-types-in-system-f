# cert/Parameter.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Boundary
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

namespace Parameter
open F17.CarrierAmplification.Continuation F17.Stream F17.FiniteSpecialisation.Relative Tm

/-- Test whether the argument still works with a shared parameter
    of type O = ∀X.X, as in the informal cut argument. -/
abbrev O := Exercise.empty
theorem okO : Ty.ok 0 O := by simp [O,Exercise.empty,Ty.ok]

theorem peelLocal {a s k u i} (dom : Domain (.arr a s) k u)
    (used : LocalAt (.arr a s) k u i) :
    ∃ k' i', Domain s k' u ∧ k = k'+1 ∧ i = i'+1 ∧ LocalAt s k' u i' := by
  obtain ⟨r,wire,mem⟩ := used
  cases dom with
  | here => simp [wires] at wire
  | arr sub =>
    simp only [wires,List.getElem?_map,Option.map_eq_some_iff] at wire
    obtain ⟨j,e,rfl⟩ := wire
    exact ⟨_,_,sub,rfl,rfl,r,e,mem⟩

theorem peelScope {x : Site} {d r a s} (path : InScope x d r) (eq : x.ty = .arr a s) :
    ∃ i, x.pos = i+1 ∧ InScope ⟨s,i⟩ d r := by
  induction path with
  | fresh dom wire =>
    rw [eq] at dom wire
    cases dom with
    | here => simp [wires] at wire
    | arr sub =>
      simp only [wires,List.getElem?_map,Option.map_eq_some_iff] at wire
      obtain ⟨j,e,ix⟩ := wire
      exact ⟨_,ix.symm,.fresh sub e⟩
  | pass _ dom ih =>
    obtain ⟨i,ix,h⟩ := ih
    exact ⟨i,ix,.pass h dom⟩

theorem peelSame {a s d i j} (hor : Horizontal ⟨d,i⟩ ⟨d,j⟩) (eq : d = .arr a s) :
    ∃ i' j', i = i'+1 ∧ j = j'+1 ∧ Horizontal ⟨s,i'⟩ ⟨s,j'⟩ := by
  subst d
  cases hor with
  | share dom l r =>
    obtain ⟨k,x,ds,hk,hi,ux⟩ := peelLocal dom l
    obtain ⟨k',y,_,hk',hj,uy⟩ := peelLocal dom r
    have : k = k' := by omega
    subst k'
    exact ⟨_,_,hi,hj,.share ds ux uy⟩

theorem peelTall {x n s a} (path : Tall x n) (eq : x.ty = .arr a s) :
    ∃ i, x.pos = i+1 ∧ Tall ⟨s,i⟩ n := by
  induction path with
  | one bind =>
    rw [eq] at bind
    generalize ep : Site.pos _ = i at bind ⊢
    cases bind with
    | arr sub => exact ⟨_,rfl,.one sub⟩
  | same hor _ ih =>
    cases hor with
    | share dom l r =>
      obtain ⟨i,j,hi,hj,edge⟩ := peelSame (.share dom l r) eq
      obtain ⟨j',hj',path⟩ := ih eq
      have : j = j' := Nat.succ.inj (hj.symm.trans hj')
      subst j'
      exact ⟨i,hi,.same edge path⟩
  | down vert path _ =>
    cases vert with
    | share scope dom use loc =>
      obtain ⟨i,ix,h⟩ := peelScope scope eq
      exact ⟨_,ix,.down (.share h dom use loc) path⟩

theorem peelOwn {x u s a} (own : Owns x u) (eq : x.ty = .arr a s) :
    ∃ i, x.pos = i+1 ∧ Owns ⟨s,i⟩ u := by
  induction own with
  | child dom loc =>
    change _ = Ty.arr _ _ at eq
    simp only at eq
    subst_vars
    obtain ⟨_,i,sub,_,ix,used⟩ := peelLocal dom loc
    exact ⟨i,ix,.child sub used⟩
  | same hor _ ih =>
    cases hor with
    | share dom l r =>
      obtain ⟨i,j,hi,hj,edge⟩ := peelSame (.share dom l r) eq
      obtain ⟨j',hj',path⟩ := ih eq
      have : j = j' := Nat.succ.inj (hj.symm.trans hj')
      subst j'
      exact ⟨i,hi,.same edge path⟩

theorem existsBinder {s} (o : Ty.ok 0 s) : ∃ i, Binder s i := by
  induction s with
  | var => simp [Ty.ok] at o
  | arr _ _ _ ih =>
    obtain ⟨_,sub⟩ := ih o.2
    exact ⟨_,.arr sub⟩
  | all => exact ⟨_,.first⟩

theorem noChild {k u} (e : Domain O k u) : False := by
  cases e with
  | all sub => cases sub

theorem noScope {x u r} (h : InScope x u r) (eq : x.ty = O) : False := by
  induction h with
  | fresh dom _ => rw [eq] at dom; exact noChild dom
  | pass _ _ ih => exact ih

theorem noShare {x y} (h : Horizontal x y) (eq : x.ty = O) : False := by
  cases h with
  | share dom _ _ => simp only at eq; rw [eq] at dom; exact noChild dom

theorem simple {x n} (h : Tall x n) (eq : x.ty = O) : n = 1 := by
  cases h with
  | one => rfl
  | same hor _ => exact (noShare hor eq).elim
  | down vert _ =>
    cases vert with
    | share scope _ _ _ => exact (noScope scope eq).elim

theorem noOwned {x u} (h : Owns x u) (eq : x.ty = O) : False := by
  cases h with
  | child dom _ => simp only at eq; rw [eq] at dom; exact noChild dom
  | same hor _ => exact noShare hor eq

theorem lightweight {s u w} (o : Ty.ok 0 s) (h : Written u w) (eq : u = O) : Written s w := by
  induction h with
  | empty => exact .empty
  | inside sub _ ih =>
    cases sub with
    | self => exact ih eq
    | step dom _ => rw [eq] at dom; exact (noChild dom).elim
  | single len =>
    rw [simple len eq]
    obtain ⟨i,e⟩ := existsBinder o
    exact .single (x:=⟨_,i⟩) (.one e)
  | join _ own _ _ => exact (noOwned own eq).elim

theorem peel {s d w} (o : Ty.ok 0 s) (h : Written d w) (eq : d = .arr O s) : Written s w := by
  induction h with
  | empty => exact .empty
  | inside sub word ih =>
    cases sub with
    | self => exact ih eq
    | step dom tail =>
      rw [eq] at dom
      cases dom with
      | here => exact lightweight o (.inside tail word) rfl
      | arr rest => exact .inside (.step rest tail) word
  | single len =>
    obtain ⟨_,_,smaller⟩ := peelTall len eq
    exact .single smaller
  | join len own sub _ =>
    obtain ⟨i,ix,smaller⟩ := peelTall len eq
    obtain ⟨j,jx,owns⟩ := peelOwn own eq
    have : i = j := by omega
    subst j
    exact .join smaller owns sub

theorem addOne {s w} (o : Ty.ok 0 s) (word : Written s w) :
    Written (.arr O (Z s)) (w ++ [1]) := by
  have eq : Z s = .all (.arr (.arr s (.var 0)) (.var 0)) := by
    simp [Z,liftClosed o,a]
  rw [eq]
  refine .join (x:=⟨_,1⟩) (.one (.arr .first)) (.child (.arr (.all .here)) ?_)
    (.inside (.step .here .self) word)
  exact ⟨0,rfl,.inr rfl⟩

theorem weaken {n Γ m t} (h : Has n Γ m t) (extra : List Ty) : Has n (Γ ++ extra) m t := by
  induction h generalizing extra with
  | var e => exact .var (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).choose];exact e)
  | app _ _ a b => exact .app (a _) (b _)
  | lam o _ ih => exact .lam o (ih _)
  | inst _ o ih => exact .inst (ih _) o
  | gen _ ih => exact .gen (by rw [List.map_append]; exact ih _)

/-- Act on functions pointwise in the parameter z. -/
def point (u : Ty) (e : Tm) :=
  lam (.arr O u) (lam O (app (app e (var 0)) (app (var 1) (var 0))))

theorem pointTyped {u v e} (o : Ty.ok 0 u) (h : Has 0 [] e (.arr O (.arr u v))) :
    Has 0 [] (point u e) (.arr (.arr O u) (.arr O v)) :=
  .lam ⟨okO,o⟩ (.lam okO (.app (.app (weaken h [O,.arr O u]) (.var rfl))
    (.app (.var rfl) (.var rfl))))

def AtParameter (e d : Tm) : Prop :=
  Conv (app (app d (var 1)) (app (app e (var 1)) (var 0))) (var 0)

theorem pointLaw {u v e d}
    (he : Has 0 [] e (.arr O (.arr u v))) (hd : Has 0 [] d (.arr O (.arr v u)))
    (law : AtParameter e d) :
    Conv (app (point v d) (app (point u e) (var 0))) (var 0) := by
  have h := Conv.replace law u (app (var 1) (var 0))
  simp [put,subst he,subst hd] at h
  have a := Conv.beta (.arr O v) (lam O (app (app d (var 0)) (app (var 1) (var 0))))
    (app (point u e) (var 0))
  simp [point,put,liftAt,subst hd,still he] at a
  apply a.trans
  apply Conv.trans _ (Conv.eta O (var 0))
  apply Conv.lam
  apply Conv.trans _ h
  apply Conv.app .refl
  have f := Conv.beta (.arr O u) (lam O (app (app e (var 0)) (app (var 1) (var 0)))) (var 1)
  simp [put,liftAt,subst he] at f
  apply Conv.trans (Conv.app f .refl)
  have g := Conv.beta O (app (app e (var 0)) (app (var 2) (var 0))) (var 0)
  simp [put,subst he] at g
  exact g

/-- A single shared parameter of type ∀X.X can supply any finite
    extra environment at closed types by instantiation. The theorem
    uses the two closed abstractions over that parameter. -/
theorem noParameter {s e d} (o : Ty.ok 0 s)
    (he : Has 0 [] e (.arr O (.arr (Z s) s)))
    (hd : Has 0 [] d (.arr O (.arr s (Z s)))) : ¬ AtParameter e d := by
  intro law
  have tree := fromEquation (v:=.arr O s) ⟨okO,o⟩ (pointTyped (good o) he)
    (pointTyped o hd) (pointLaw he hd law)
  obtain ⟨w,mem,top⟩ := maximum s
  obtain ⟨v,word,le⟩ := transferAll tree (addOne o mem)
  exact (List.le_trans le (top v (peel o word rfl))) (longer w 1)

#print axioms peel
#print axioms pointLaw
#print axioms noParameter
end Parameter
end Cut17.Numbered.Shadow

````
