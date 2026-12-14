import FrontierResearch.IteratorH.Transfer
import FrontierResearch.IteratorH.Criterion

/-! Instantiate the abstract transfer at the policy used for the open
equation. The probe witnesses the compound condition in the second
interpretation, without requiring membership of the constructor. -/
namespace F17.Layered.IteratorH
open Pure.Model
open PairLaw (Binary Column initial init)
open Tags (Can Assignment codes ap bot cb cp closedAp)
open Second (Rows Ready)
open Cofinal (total)

theorem flexible (w c) : Rows (policy w c) := by
  constructor
  · intro t i p e q h m
    obtain ⟨k,a,_,d,b,_⟩ := h.2.1.resolve_left m
    exact ⟨k,a,d,b⟩
  intro t i p e q s g v h same fixed u
  obtain ⟨n,f⟩ := h.1
  refine ⟨⟨n+s+1,fun r b => (same r (Nat.ne_of_gt (by omega))).trans (f r (by omega))⟩,?_,?_⟩
  · rcases h.2.1 with z|⟨k,a,b,d,y,l⟩
    · exact .inl z
    refine .inr ⟨k,a,b,d,(fixed (by omega)).trans y,?_⟩
    exact fun x ne => (u _ _ ⟨p.base,fun _ => Can.base _,l x ne⟩).2.2
  intro m
  rcases h.2.2 m with ok|⟨k,r⟩
  · exact .inl (u _ _ ok)
  exact .inr ⟨k,(u _ _ ⟨p.base,fun _ => Can.base _,r⟩).2.2⟩

def misses (w : D) :=
  ∀ μ ν, ¬ Refine.holds 0 K (add total μ) (add Tags.tiny ν) w

variable {w : D}

theorem accepted (h : misses w) (c j σ π δ μ ν) :
    Second.holds (policy w c) j M σ π δ μ ν bot (probe w j) := by
  intro t _ i p e b d q perm x cx _ _ _ hx y cy _
  rw [picks,Tags.apBot,Tags.apBot]
  split
  · next hit =>
    obtain ⟨rfl,rfl⟩ := perm.2.1 hit.1
    rw [Paired.reportAt cx cy]
    rcases perm.1.2.1 with u|⟨k,eq,_,_,_,z⟩
    · omega
    exact (z x (by rintro rfl; exact h _ _ hx)).2.2
  rw [run,Tags.apBot,Tags.apBot]
  exact q.base

theorem ready (h : misses w) (c j) : Ready (policy w c) j := by
  refine ⟨fun a => a.1,?_,?_⟩
  · intro t i p e q a
    rcases a.2.1 with eq|⟨k,eq,_⟩ <;> omega
  intro τ σ π δ μ ν l ev t k
  obtain ⟨n,a⟩ := ev
  refine ⟨⟨⟨n,?_⟩,.inl rfl,?_⟩,by intro e; omega,fun u => False.elim (u rfl)⟩
  · intro i big
    rw [PairLaw.interp,a i big]
  intro eq
  have et := rigidM t ⟨k,τ,l,eq⟩
  subst t
  exact .inr ⟨j,Tags.basic _ _ _ _,Refine.basic _ _ _ _,accepted h c j σ π δ μ ν⟩

theorem member (h : misses w) {c t} (hc : Has 0 [] c (.arr t M)) : Member w c :=
  (flexible w c).member (ready h c) (free _ _ _) hc

end F17.Layered.IteratorH
