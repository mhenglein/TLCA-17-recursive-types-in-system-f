# The invariant source position under change of context

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Copied

namespace Colour117
open F17 F17.CutSub FirstPass Cut17.Numbered R2Split R2Head

/-- The invariant position is the quotient. The key itself changes when
    the typing context has a different length. The new unpacking may even
    choose other type substitutions in the saved code. -/
def Points (v : FirstPass.V) (i pos : Nat) :=
  ∀ {x Γ key}, Unpack (FirstPass.erase v) x →
    Conv (selected Γ x) (.var key) →
    key = row Γ.length pos i ∧ (i < Γ.length → key / Γ.length = pos)

def Realized (v : FirstPass.V) (i pos : Nat) :=
  ∃ x Γ key, Unpack (FirstPass.erase v) x ∧ i < Γ.length ∧
    Contributes Γ x i key ∧ key / Γ.length = pos

theorem Points.fixed {v i p p'} (h : Points v i p) (g : Realized v i p') :
    p' = p := by
  obtain ⟨_,_,_,e,lt,c,rfl⟩ := g
  exact (h e c.2.2.1).2 lt

theorem Points.typed {v i p} (h : Points v i p)
    {Γ j x ty} (e : Unpack (FirstPass.erase v) x)
    (wt : Has j Γ x ty) (lt : i < Γ.length) (raw : Conv x (.var i)) :
    Leaf x p i ∧ Contributes Γ x i (row Γ.length p i) := by
  obtain ⟨_,_,k,_,leaf,ct,_,sel,uniq,_,_⟩ := select wt raw
  have eq := h e sel
  exact ⟨eq.2 lt ▸ leaf,eq.1 ▸ (show Contributes Γ x i k from ⟨leaf,ct,sel,uniq⟩)⟩

theorem Trip.invariant {v s l j d n m past k h hist i t o Γ x key place path q}
    {a : D v} {deck : Deck l} {p : Tape a} {u : Colours s} {decl : Paint t}
    {out : Rack deck} {log}
    (r : Trip (z:=.ref i t) (c:=.ref o) n m past k h hist
      p (startRack q u j d) (.ref place path decl) out log)
    (e : Unpack (FirstPass.erase v) x)
    (chosen : Contributes Γ x i key) (lt : i < Γ.length) :
    Points v i (key / Γ.length) := by
  obtain ⟨p',_,_,w,_⟩ := r.resplit (compareRoot p) (compareArgs _ _ u (old []) _ _)
  cases p' with
  | ref stamp _ _ =>
    obtain ⟨b,rfl,hit⟩ := identifies w _ _ (initialValue e a chosen.2.2.1)
    have pos : key / Γ.length = b := by
      rw [← hit]
      simp [row,Nat.add_mul_div_left _ _ (show 0 < Γ.length by omega),Nat.div_eq_of_lt lt]
    rw [pos]
    intro y Δ z other picked
    obtain ⟨b',st,occ⟩ := identifies w _ _ (initialValue other a picked)
    cases st
    refine ⟨occ.symm,fun small => ?_⟩
    rw [← occ]
    simp [row,Nat.add_mul_div_left _ _ (show 0 < Δ.length by omega),Nat.div_eq_of_lt small]

theorem Walk.position {t b ds v s u} {first : Palette t b ds} {d : Ty} {q r : Region}
    {left : Colours s} {right : Colours u} {i j n m : Nat} {past : List Event} {pages : Pages}
    {a : D v} {p : Tape a} {target : Incoming}
    (walk : Walk t b ds first d q r left right i j n m past pages p target) :
    ∃ pos, Realized v i pos ∧ Points v i pos ∧ incoming p pos = some target := by
  cases walk with
  | head _ _ _ _ _ _ _ e decl _ chosen lookup _ _ trip _ _ _ _ _ _ =>
    have lt := (List.getElem?_eq_some_iff.mp decl).choose
    exact ⟨_,⟨_,_,_,e,lt,chosen,rfl⟩,trip.invariant e chosen lt,lookup⟩


theorem Points.both {v i p i' p'} (h : Points v i p) (r : Realized v i p)
    (g : Points v i' p') (s : Realized v i' p') :
    i = i' ∧ p = p' := by
  have one {j q l z} (x : Points v j q) (y : Points v l z) (w : Realized v l z)
      (le : j ≤ l) : j = l ∧ q = z := by
    obtain ⟨_,_,_,e,lt,c,rfl⟩ := w
    have u := x e c.2.2.1
    have r := u.2 (by omega)
    have k := (y e c.2.2.1).1
    rw [r] at k
    exact ⟨Nat.add_right_cancel (u.1.symm.trans k),r.symm⟩
  rcases Nat.le_total i i' with a|a
  · exact one h g s a
  · obtain ⟨x,y⟩ := one g h r a
    exact ⟨x.symm,y.symm⟩

/-- The cut, carrier, histories and palette may differ. Agreement on the
    input tape suffices. With only the same unlabelled value the common
    name and position are forced, but we make no claim about the payload. -/
theorem Walk.agreement {t b ds v s u} {first : Palette t b ds} {d : Ty} {q r : Region}
    {left : Colours s} {right : Colours u} {i j n m : Nat} {past : List Event} {pages : Pages}
    {a : D v} {p : Tape a} {target : Incoming}
    {t' b' ds' s' u'} {first' : Palette t' b' ds'} {d' : Ty} {q' r' : Region}
    {left' : Colours s'} {right' : Colours u'} {i' j' n' m' : Nat} {past' : List Event}
    {pages' : Pages} {target' : Incoming}
    (walk : Walk t b ds first d q r left right i j n m past pages p target)
    (other : Walk t' b' ds' first' d' q' r' left' right' i' j' n' m' past' pages' p target') :
    i = i' ∧ target = target' := by
  obtain ⟨_,ex,h,lookup⟩ := walk.position
  obtain ⟨_,ey,g,otherLookup⟩ := other.position
  obtain ⟨eq,rfl⟩ := h.both ex g ey
  exact ⟨eq,Option.some.inj (lookup.symm.trans otherLookup)⟩


theorem freeBound {x pos i} (f : Leaf x pos i) {k} (bd : x.bound k) : i < k := by
  induction f generalizing k with
  | var => exact bd
  | left _ ih => exact ih bd.1
  | right _ ih => exact ih bd.2
  | inst _ ih | gen _ ih => exact ih bd
  | lam _ ih => exact Nat.lt_of_succ_lt_succ (ih (k:=k+1) bd)

theorem rootAddress {e d : Tm} {pos : Nat} (hd : d.bound 0) (he : e.bound 0)
    (p : Leaf (.app d (.app e (.var 0))) pos 0) : pos = leaves d + leaves e := by
  cases p with
  | left h => exact False.elim (Nat.not_lt_zero _ (freeBound h hd))
  | right h =>
    cases h with
    | left h => exact False.elim (Nat.not_lt_zero _ (freeBound h he))
    | right h => cases h; rfl

/-- At the raw root there is a closed formula for the invariant position.
    A larger typing context changes the key by exactly its new row width. -/
theorem rootPoint {u v : Ty} {e d : Tm} (ok : v.ok 0)
    (he : Has 0 [] e (.arr u v)) (hd : Has 0 [] d (.arr v u))
    (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    let pos := leaves d + leaves e
    Points (root u v e d) 0 pos ∧ Realized (root u v e d) 0 pos ∧
    ∀ Δ, Contributes (u::Δ) (.app d (.app e (.var 0))) 0 ((Δ.length+1)*pos) := by
  cases fromRawBoth ok he hd raw with
  | head node _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,walk⟩ := node
    obtain ⟨pos,r,h,_⟩ := walk.position
    have un : Unpack (FirstPass.erase (root u v e d)) (.app d (.app e (.var 0))) := by
      apply appOk (closeOk hd)
      exact appOk (p:=close e) (q:=.ref 0 (at0 base u)) (closeOk he) .ref
    have wt (Δ : List Ty) : Has 1 (u::Δ) (.app d (.app e (.var 0))) u := by
      have more : Next (u::Δ) [] := by intro i a x; simp at x
      exact .app (pad hd (by decide) more) (.app (pad he (by decide) more) (.var rfl))
    have eq := rootAddress hd.bound he.bound (h.typed un (wt []) (Nat.zero_lt_succ _) raw).1
    subst pos
    refine ⟨h,r,fun Δ => ?_⟩
    simpa only [row,List.length_cons,Nat.zero_add] using
      (h.typed un (wt Δ) (Nat.zero_lt_succ _) raw).2

/-- The copied-gate example has five variable leaves before the only free one.
    A key alone would incorrectly distinguish the two presentations. -/
theorem Copied.changeWidth :
    let x := Tm.app Copied.dec (.app Copied.enc (.var 0))
    Contributes [Copied.U] x 0 5 ∧ Contributes [Copied.U,Copied.V0] x 0 10 ∧
    Points (root Copied.U Copied.V0 Copied.enc Copied.dec) 0 5 := by
  obtain ⟨common,_,all⟩ := rootPoint Copied.scopedV Copied.encode Copied.decode Copied.inverse
  exact ⟨all [],all [Copied.V0],common⟩

end Colour117
````
