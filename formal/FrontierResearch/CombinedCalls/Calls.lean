import FrontierResearch.CombinedCalls.Context

namespace F17.Layered.CombinedCalls
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp initial)
open Diagonal (Assign legal code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open F17.Layered.Rows

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open Paired (Trial domain)

def trial (j : Nat) : Trial :=
  ⟨large a,j+1,FixedPrefix.Separation.read,FixedPrefix.Separation.sample.legal,
    FixedPrefix.Separation.passes _ _⟩

theorem fits (j) : Fits id (trial j) := fun _ => FixedPrefix.Separation.passes _ _

theorem earlier {i j : Nat} (lt : i < j+2) : codes.get i ≠ codes.get (j+2) := by
  intro e
  have h : codes.get i (Tags.token (j+1)) := by rw [e]; exact Ent.refl
  exact (Nat.ne_of_lt lt) (Tags.privateToken h)

theorem silent {x j i} (z : (domain (trial j) 0).holds x)
    (ne : i ≠ j+2) (t) : run x (codes.get i) (code t) = bot := by
  change x = bot ∨ x = (trial j).probe 0 at z
  rcases z with rfl|rfl
  · simp only [run, Tags.apBot]
  rw [Paired.Trial.picks,if_neg (fun h => ne h.1)]

/-- A hit identifies the named predicate and one row where this
variable has the total predicate. No other column needs to be fixed. -/
theorem variableCall {out τ ζ σ π δ ρ s j k m}
    (v : Context out 4 ΓD τ ζ σ π δ ρ s)
    (z : (domain (trial j) 0).holds (ρ 4))
    (miss : ζ k = codes.get (j+2) → π k = name (large a) →
      δ (j+1,Cofinal.total) k = Cofinal.total →
      Tags.val m ζ s ≠ FixedPrefix.Separation.read) :
    Rows.holds (Rows.policy id out) (.var k) σ π δ
      (val (leaf (.var k) m) (coded τ) ζ ρ s) := by
  obtain ⟨i,t,tag,eq,p⟩ := v.choices k
  change (σ k).holds (run (run (ρ 4) (ζ k) (code (τ k))) (Tags.val m ζ s) (val m (coded τ) ζ ρ s))
  rw [tag]
  change ρ 4 = bot ∨ ρ 4 = (trial j).probe 0 at z
  rcases z with h|h
  · simp only [h,run,Tags.apBot]; exact (σ k).base
  rw [h,Trial.picks]
  split
  · next hit =>
    obtain ⟨⟨b,u⟩,col,diff⟩ := p.2.1 (j+1) hit.1
    have et : t = large a := (Paired.distinct (u.symm.trans hit.2)).1
    subst t
    rw [Paired.reportAt (Tags.closedVal _ v.lower.left.g v.lower.left.r)
      (closed _ (valid τ) v.lower.left.g v.valid v.lower.left.r)]
    apply diff
    apply miss (tag.trans (congrArg codes.get hit.1)) eq.symm
    exact (congrFun col (j+1,Cofinal.total)).trans (if_pos rfl)
  simp only [run,Tags.apBot]; exact (σ k).base

theorem allCalls {out τ ζ σ S T π δ ρ s j}
    (v : Context out 4 ΓD τ ζ σ (add S (add T π)) δ ρ s)
    (z : (domain (trial j) 0).holds (ρ 4))
    (pn : s 10 = bot) (nn : s 4 = bot)
    (same : δ (j+1,Cofinal.total) 3 = π 1)
    (oldB : ζ 2 ≠ codes.get (j+2)) (oldA : ζ 3 ≠ codes.get (j+2))
    (E m) (ok : Ty.ok 4 E) (h : Has 4 ΓD m (H E)) :
    Rows.holds (Rows.policy id out) E σ (add S (add T π)) δ (val (leaf E m) (coded τ) ζ ρ s) := by
  by_cases e : ∃ k, E = Ty.var k
  · obtain ⟨k,rfl⟩ := e
    apply variableCall v z
    intro tag p t
    change k < 4 at ok
    match k with
    | 0 =>
      change S = name (large a) at p
      subst S
      apply Rows.single h v.lower.left _ pn nn tag
      have g : ∀ x, Closed x → (δ (j+1,Cofinal.total) 0).holds x →
          (δ (j+1,Cofinal.total) 3).holds (ap (s 2) x) :=
        (v.lower.right (j+1,Cofinal.total)).p 2 (.arr a (.var 3)) rfl
      rw [t,same] at g
      exact fun x cx => g x cx trivial
    | 1 =>
      change T = name (large a) at p
      subst T
      exact singleZ h v.lower.left pn nn tag
    | 2 => exact False.elim (oldB tag)
    | 3 => exact False.elim (oldA tag)
  have tz : Tags.tag E ζ = codes.get 0 := by
    cases E with
    | var k => exact False.elim (e ⟨k,rfl⟩)
    | _ => rfl
  rw [leaf,val,val,val,tz,Diagonal.packed v.legal,silent z (by omega)]
  simp only [run,Tags.apBot]
  exact Rows.basic _ _ _ _ _
end F17.Layered.CombinedCalls
