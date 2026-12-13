import FrontierResearch.NegChoices.AnyAll

/-! A single active auxiliary coordinate per copy has degree zero.
A single varying sequence of letters can witness all the failures. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Tags (bot ap apBot)

def isolated (i : Letters) (x : Row) :=
  (∀ m, x (m,none) = bot) ∧ ∀ m j, j ≠ i m → x (m,some j) = bot

theorem isolated.apply {i x} (h : isolated i x) (y) : isolated i (act x y) :=
  ⟨fun m => by rw [act,h.1,apBot],fun m j v => by rw [act,h.2 _ _ v,apBot]⟩

theorem isolated.fullAt {i x} (h : isolated i x) (n) : full.holds n x := by
  refine ⟨always ?_,⟨fun m => [i m],1,fun _ => by simp⟩,always ?_⟩
  · intro m
    rw [h.1]
    exact ⟨fun v => v,fun _ v => False.elim v⟩
  intro m j v
  unfold off
  rw [h.2 _ _ (by simpa using v)]
  exact fun _ a => a

theorem chooseLetter {k W} (h : Alphabet W k) (m) : ∃ i, i ∈ k m :=
  ⟨_,List.getElem_mem (n := 0) (by rw [h.length]; unfold size; omega)⟩

/-- One sequence can select an arbitrary local failure in every copy. -/
theorem allSoon {k W} (a : Alphabet W k) {p : Nat → Ty → Prop}
    (v : ∀ t, over k t → Soon (fun m => p m (t m))) :
    Soon (fun m => ∀ i ∈ k m, p m i) := by
  have pick (m) : ∃ i ∈ k m, p m i → ∀ j ∈ k m, p m j := by
    by_cases u : ∀ j ∈ k m, p m j
    · obtain ⟨i,h⟩ := chooseLetter a m
      exact ⟨i,h,fun _ => u⟩
    have y : ∃ j ∈ k m, ¬ p m j := by
      obtain ⟨j,h⟩ := Classical.not_forall.mp u
      exact ⟨j,Classical.byContradiction (fun e => h (fun c => False.elim (e c))),
        fun v => h (fun _ => v)⟩
    obtain ⟨j,h,b⟩ := y
    exact ⟨j,h,fun z => False.elim (b z)⟩
  exact (v (fun m => Classical.choose (pick m)) (fun m => (Classical.choose_spec (pick m)).1)).imp
    (fun m => (Classical.choose_spec (pick m)).2)

namespace Boundary
open Tags (eval cp)
open Fibre (hi)
open Diagonal (code)

theorem isolatedAny (k i) : isolated i (anyLetter k i) :=
  ⟨fun _ => rfl,fun _ _ v => by rw [anyLetter,if_neg v]⟩

theorem bandAny {W k} (a : Alphabet W k) (b n i) :
    holds W G (env (band b)) n (anyLetter k i) := by
  intro r _ h c v
  have u := (testS a).mp v
  refine ⟨((isolatedAny _ _).apply _).fullAt _,?_⟩
  have e : Soon (fun m => ∀ t ∈ k m, ∀ j ∉ plus b r.sets m,
      ¬ ap (ap (h (m,some j)) (code t)) hi .ground) := by
    apply allSoon a
    intro t w
    exact (u r (stay _) t w (diag hi) (fun _ => cp _)).2.imp
      (fun _ z _ y => z _ y .ground)
  refine e.imp fun m o j l t y => ?_
  change ap (anyLetter k i (m,some j)) (h _) t at y
  by_cases p : j = i m
  · rw [anyLetter,if_pos p,eval (oneFin _) (c _)] at y
    obtain ⟨z,d,hz⟩ := y
    exact o z d j l hz
  rw [(isolatedAny k i).2 m j p,apBot] at y
  exact y

theorem noBand {W k} (a : Alphabet W k) (b n) :
    ¬ holds W double (env (band b)) n (allLetters k) := by
  intro h
  let s := fun m => outside (plus b n.sets m)
  let i := fun m => Classical.choose (s m)
  obtain ⟨r,u⟩ := (h n (stay _) _ (anyGood k i) (bandAny a b n i)).2
  exact u r (Nat.le_refl r) _ (Classical.choose_spec (s r)) _ (atChosen _ _ r)

end Boundary
end F17.NegChoices
