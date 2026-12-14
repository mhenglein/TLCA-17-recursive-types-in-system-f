import FrontierResearch.StagedRequests.Split

/-! The answer test is permissive strictly after the test stage.
Consequently the common witness is available at that stage. -/
namespace F17.StagedRequests
open Pure.Model Growth FiniteSpecialisation.Relative
open Diagonal (vv validVV code key hit)
open Tags (bot cb cp ap)

def request (b : Ty) (j p : Row) : Row := fun u => CarrierAmplification.request b (j u) (p u)
theorem requestGood (b j p) : good (request b j p) :=
  fun _ => CarrierAmplification.closedRequest _ _ _

def record (b : Ty) (j r p : Row) : Row :=
  fun u => ExactStep.record (code b) (j u) (r u) (p u)

def exclude (m : Nat) (b : Ty) (j p : Row) : Can where
  holds k x := k ≤ m → x ≠ record b j (diag bot) p
  base _ _ e := (ExactStep.present b (j none) bot (p none)).symm (congrFun e none)
  later h v a := v (Nat.le_trans h a)

theorem fields {i b j v r w p} (e : record i j r p = record b v (diag bot) w) :
    i = b ∧ j = v ∧ p = w := by
  have h u := ExactStep.fields (congrFun e u)
  exact ⟨(hit _ _).mp ((h none).1.symm ▸ (show code b (key b) from Ent.refl)),
    funext fun u => (h u).2.1,funext fun u => (h u).2.2.2⟩

theorem runStep (i) {j r p} (hj : good j) (hr : good r) (hp : good p) :
    act (act (act (act (diag ExactStep.step) (diag (code i))) j) r) p = record i j r p :=
  funext fun u => ExactStep.run (show Closed (code i) from cp _) (hj u) (hr u) (hp u)

theorem run (b j p i) {s} (hs : good s) :
    act (act (request b j p) (diag (code i))) s =
      act (act (act (act s (diag (code b))) j) (diag bot)) p :=
  funext fun u => CarrierAmplification.run _ _ _ _ (hs u)

def fits (W : Policy) (n b : Ty) (m : Nat) (j p : Row) :=
  ∃ q, W b q ∧
    (∀ k, m ≤ k → ∀ x, good x → q.holds k x → holds W n initial k (act j x)) ∧
    ∀ k, m ≤ k → ∀ i : Ty, i.ok 0 → ∀ v, W i v →
      ∀ l, k ≤ l → ∀ z, good z → v.holds l z → q.holds l (act (act p (diag (code i))) z)

variable {n b : Ty} {W : Policy} {e d : Tm} {m : Nat} {j p : Row}

theorem access (o : b.ok 0) (a : free W) (hj : good j) (hp : good p) :
    holds W (T n) initial m (request b j p) ↔ fits W n b m j p := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    have cs : good (diag ExactStep.step) := fun _ => ExactStep.closedStep
    have test : (exclude m b j p).holds m
        (act (act (request b j p) (diag (code vv))) (diag ExactStep.step)) := by
      apply h m (Nat.le_refl _) vv validVV _ (a.1 _) m (Nat.le_refl _) _ cs
      intro k mk i _ q u l kl f cf hf r lr v cv _ t rt x cx hx
      rw [runStep _ cf cv cx]
      intro tm eq
      obtain ⟨rfl,rfl,rfl⟩ := fields eq
      have : t = m := by omega
      have : l = m := by omega
      subst t l
      apply bad
      refine ⟨q,u,?_,hx⟩
      intro time z y cy hy
      have y' := hf _ z _ cy hy
      rw [weaken,weaken] at y'
      exact y'
    rw [run _ _ _ _ cs,runStep _ hj goodBot hp] at test
    exact test (Nat.le_refl _) rfl
  · rintro ⟨q,hq,jq,pq⟩ k mk i _ v _ l kl s cs hs
    rw [run _ _ _ _ cs]
    have ml := Nat.le_trans mk kl
    apply hs l (Nat.le_refl _) b o q hq l (Nat.le_refl _) j hj _
      l (Nat.le_refl _) _ goodBot _ l (Nat.le_refl _) p hp
    · exact fun t z => pq t (Nat.le_trans ml z)
    · intro t z x cx hx
      rw [weaken,weaken]
      exact jq _ (Nat.le_trans ml z) _ cx hx
    · intro t _ x _ _
      rw [actBot]
      exact v.base _

theorem exactChoice (h : Embeds 0 (T n) n e d) (o : b.ok 0) (a : free W)
    (hj : good j) (hp : good p) :
    holds W n initial m (encode e (request b j p)) ↔ fits W n b m j p :=
  (reflect h a (requestGood _ _ _)).trans (access o a hj hp)

end F17.StagedRequests
