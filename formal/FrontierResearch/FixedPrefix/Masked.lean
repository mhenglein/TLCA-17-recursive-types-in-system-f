import FrontierResearch.FixedPrefix.Forced

namespace F17.FixedPrefix
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

open Layered.Request
open Tags (val)

/-- A sequence of applications and type instantiations starting from slot l. -/
def starts (l : Nat) : Tm → Bool
  | .var i => i == l
  | .app f _ | .inst f _ => starts l f
  | _ => false

/-- An occurrence of k is harmless inside an argument to a spine headed by l. -/
def masked (k l : Nat) : Tm → Bool
  | .var i => i != k
  | .app f x => starts l f || (masked k l f && masked k l x)
  | .lam _ b => masked (k+1) (l+1) b
  | .gen b | .inst b _ => masked k l b

theorem strict {m l ζ s} (p : starts l m = true) (z : s l = bot) : val m ζ s = bot := by
  induction m with
  | var i => simpa [val,show i = l by simpa [starts] using p] using z
  | inst f t a => rw [val,a p,Tags.apBot]
  | app f x a _ => rw [val,a p,Tags.apBot]
  | _ => contradiction

theorem unchanged {m k l ζ s s'} (p : masked k l m = true) (z : s l = bot) (z' : s' l = bot)
    (e : ∀ i, i ≠ k → s i = s' i) : val m ζ s = val m ζ s' := by
  induction m generalizing k l ζ s s' with
  | var i => exact e i (by simpa [masked] using p)
  | app f x a b =>
    simp only [masked,Bool.or_eq_true,Bool.and_eq_true] at p
    rcases p with h|⟨u,v⟩
    · rw [val,val,strict h z,strict h z',Tags.apBot,Tags.apBot]
    rw [val,val,a u z z' e,b v z z' e]
  | inst f t a => rw [val,val,a p z z' e]
  | gen f a =>
    rw [val,val]
    apply Tags.absEq
    intro u _
    exact a p z z' e
  | lam t f a =>
    rw [val,val]
    apply Tags.absEq
    intro u _
    apply a (k := k+1) (l := l+1) p z z'
    intro i ne
    cases i with
    | zero => rfl
    | succ i => exact e i (by omega)

theorem without {π ζ s j m t} (v : Good π ΓD ζ s) (fresh : Cofinal.Fresh ζ j)
    (ht : Has 4 ΓD m t) (p : masked 9 10 m = true) (z : s 10 = bot) :
    Cofinal.holds j t π (val m ζ s) := by
  let r : Env := fun i => if i = 9 then bot else s i
  have eq : ∀ i, i ≠ 9 → s i = r i := fun i h => (if_neg h).symm
  have c : Valid r := by
    intro i
    unfold r
    split
    · exact cb
    · exact v.r _
  rw [unchanged p z (show r 10 = bot from z) eq]
  exact Cofinal.sound ht v.g c (fresh.agrees _) (Cofinal.context v eq (Cofinal.basic _ _ _))

theorem misses {m u} (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (p : masked 9 10 u = true) : ¬ Required m ReplyFinite.sample := by
  rintro ⟨d,B,ζ,s,_,z,k⟩
  obtain ⟨Z,ζ',s',w,_,l,eq⟩ := k d (Layered.notLarge d)
  obtain ⟨j,f⟩ := Cofinal.chooseFresh w.l
  have a := without w f ht p ((l.2 5).trans z)
  rw [← Tags.sound e w.g w.r,eq] at a
  exact Cofinal.fails _ _ _ a

theorem excludes {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (p : masked 9 10 u = true) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor m) r :=
  fun law => misses e ht p (necessary (f := P a) h hr law ReplyFinite.sample)

end F17.FixedPrefix
