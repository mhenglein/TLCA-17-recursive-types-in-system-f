import FrontierResearch.PairedProbes.Forced

namespace F17.Layered.Paired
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

/-- Free type variables carry legal tags. Type abstractions may be
tested on other values when comparing whole graph functions. -/
def legalAt (d : Nat) : Ty → Bool
  | .var i => decide (d ≤ i)
  | _ => true

def Tagged (d : Nat) (ζ : Env) := ∀ i, d ≤ i → ∃ j, ζ i = codes.get j

theorem tag {d ζ t} (h : Tagged d ζ) (e : legalAt d t = true) :
    ∃ j, Tags.tag t ζ = codes.get j := by
  cases t with
  | var i => exact h i (of_decide_eq_true e)
  | _ => exact ⟨0,rfl⟩

def child (n : Nat) : Tm → Bool
  | .var i => i == n
  | _ => false

def dead (n p d : Nat) : Tm → Bool
  | .var i => i == p
  | .app f _ => dead n p d f
  | .inst f t => (child n f && legalAt d t) || dead n p d f
  | _ => false

def covered (k n p d : Nat) : Tm → Bool
  | .var i => i != k
  | .app f x => dead n p d f || (covered k n p d f && covered k n p d x)
  | .inst f _ => covered k n p d f
  | .gen b => covered k n p (d+1) b
  | .lam _ b => covered (k+1) (n+1) (p+1) d b

theorem strict {m n p d ζ s} (h : Tagged d ζ) (z : s p = bot) (sn : Silent (s n))
    (e : dead n p d m = true) : Tags.val m ζ s = bot := by
  induction m with
  | var i => simpa [Tags.val,show i = p by simpa [dead] using e] using z
  | app f x a _ => rw [Tags.val,a e,Tags.apBot]
  | inst f t a =>
    simp only [dead,Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with ⟨c,b⟩|e
    · obtain ⟨j,k⟩ := tag h b
      have q : f = .var n := by
        cases f <;> simp [child] at c ⊢
        exact c
      rw [Tags.val,q,Tags.val,k,sn]
    rw [Tags.val,a e,Tags.apBot]
  | _ => contradiction

theorem unchanged {m k n p d ζ s s'} (a : covered k n p d m = true)
    (h : Tagged d ζ) (z : s p = bot) (sn : Silent (s n))
    (e : ∀ i, i ≠ k → s i = s' i) (ik : p ≠ k) (ik' : n ≠ k) :
    Tags.val m ζ s = Tags.val m ζ s' := by
  induction m generalizing k n p d ζ s s' with
  | var i => exact e i (by simpa [covered] using a)
  | app f x u v =>
    simp only [covered,Bool.or_eq_true,Bool.and_eq_true] at a
    rcases a with q|⟨a,b⟩
    · rw [Tags.val,Tags.val,strict h z sn q,strict (s := s') h ((e _ ik).symm.trans z)
        (by rw [← e _ ik']; exact sn) q,Tags.apBot,Tags.apBot]
    rw [Tags.val,Tags.val,u a h z sn e ik ik',v b h z sn e ik ik']
  | inst f t u => rw [Tags.val,Tags.val,u a h z sn e ik ik']
  | gen f u =>
    rw [Tags.val,Tags.val]
    apply Tags.absEq
    intro x _
    apply u (d := d+1) a _ z sn e ik ik'
    rintro (_|i) l
    · omega
    exact h i (by omega)
  | lam t f u =>
    rw [Tags.val,Tags.val]
    apply Tags.absEq
    intro x _
    apply u (k := k+1) (n := n+1) (p := p+1) a h z sn _ (by omega) (by omega)
    rintro (_|i) ne
    · rfl
    exact e i (by omega)

theorem misses {m u} (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (a : covered 9 4 10 0 u = true) : ¬ Required m := by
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
  have h : Tagged 0 ζ' := by
    intro i _
    obtain ⟨w,_,b⟩ := v.l i
    exact ⟨w,b⟩
  rw [Tags.sound e v.g v.r,unchanged a h ((l.2 5).trans z) sn er (by decide) (by decide)] at eq
  have p := Cofinal.sound ht v.g c (f.agrees _) (Cofinal.context v er (Cofinal.basic _ _ _))
  rw [eq] at p
  exact Cofinal.fails _ _ _ p

theorem excludes {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u) (ht : Has 4 ΓD u (H a))
    (p : covered 9 4 10 0 u = true) (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor m) r :=
  fun law => misses e ht p (necessary (f := P a) h hr law)
end Guard
end F17.Layered.Paired
