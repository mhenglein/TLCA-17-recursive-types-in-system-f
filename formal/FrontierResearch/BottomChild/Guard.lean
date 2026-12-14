import FrontierResearch.BottomChild.Forced

namespace F17.Layered.BottomChild
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Guard
open Request (ctor)

open FixedPrefix (starts strict)

/-- Any free k must occur in a term argument to a spine headed by n or p.
The whole graph is bottom, so there is no exception at a local type binder. -/
def covered (k n p : Nat) : Tm → Bool
  | .var i => i != k
  | .app f x => starts n f || starts p f || (covered k n p f && covered k n p x)
  | .lam _ b => covered (k+1) (n+1) (p+1) b
  | .gen b | .inst b _ => covered k n p b

theorem unchanged {m k n p ζ s s'} (a : covered k n p m = true)
    (z : s p = bot) (sn : s n = bot) (e : ∀ i, i ≠ k → s i = s' i)
    (ik : p ≠ k) (ik' : n ≠ k) : Tags.val m ζ s = Tags.val m ζ s' := by
  induction m generalizing k n p ζ s s' with
  | var i => exact e i (by simpa [covered] using a)
  | app f x u v =>
    simp only [covered,Bool.or_eq_true,Bool.and_eq_true] at a
    rcases a with (q|q)|⟨a,b⟩
    · rw [Tags.val,Tags.val,strict q sn,strict q ((e _ ik').symm.trans sn),Tags.apBot,Tags.apBot]
    · rw [Tags.val,Tags.val,strict q z,strict q ((e _ ik).symm.trans z),Tags.apBot,Tags.apBot]
    rw [Tags.val,Tags.val,u a z sn e ik ik',v b z sn e ik ik']
  | inst f t u => rw [Tags.val,Tags.val,u a z sn e ik ik']
  | gen f u =>
    rw [Tags.val,Tags.val]
    exact Tags.absEq fun _ _ => u a z sn e ik ik'
  | lam t f u =>
    rw [Tags.val,Tags.val]
    apply Tags.absEq
    intro x _
    apply u (k := k+1) (n := n+1) (p := p+1) a z sn _ (by omega) (by omega)
    rintro (_|i) ne
    · rfl
    exact e i (by omega)

theorem misses {m u} (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (a : covered 9 4 10 u = true) : ¬ Required m := by
  rintro ⟨d,B,ζ,s,_,z,k⟩
  obtain ⟨Z,ζ',s',v,_,l,sn,eq⟩ := k (large d) 0 _ ReplyFinite.closed (ReplyFinite.allowed d)
  obtain ⟨j,f⟩ := Cofinal.chooseFresh v.l
  let r : Env := fun i => if i = 9 then bot else s' i
  have er : ∀ i, i ≠ 9 → s' i = r i := fun i h => (if_neg h).symm
  have c : Valid r := by
    intro i
    unfold r
    split
    · exact cb
    · exact v.r _
  rw [Tags.sound e v.g v.r,unchanged a ((l.2 5).trans z) sn er (by decide) (by decide)] at eq
  have p := Cofinal.sound ht v.g c (f.agrees _) (Cofinal.context v er (Cofinal.basic _ _ _))
  rw [eq] at p
  exact Cofinal.fails _ _ _ p

theorem excludes {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (p : covered 9 4 10 u = true) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor m) r :=
  fun law => misses e ht p (necessary (f := P a) h hr law)
end Guard
end F17.Layered.BottomChild
