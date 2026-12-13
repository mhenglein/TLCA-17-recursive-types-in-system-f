import FrontierResearch.NegChoices.AnyAll

namespace F17.NegChoices
open Pure.Model Arrays
open Tags (bot ap apBot)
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
