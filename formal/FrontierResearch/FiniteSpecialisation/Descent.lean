import FrontierResearch.FiniteSpecialisation.Joint
namespace F17.FiniteSpecialisation.Joint
open Tm Diagonal Pure.Model Height
open Tags (ap bot cb codes allTags)
def O := Ty.all a
-- k,l,g,f,h,x,w
def coldField := lam (K a) (app (app (inst (var 0) O)
    (lam O (app (var 3) (app (inst (inst (var 0) N) (.var 1)) (var 5)))))
    (gen (lam a (var 7))))
def cold := lam O (app (lam (P N) (gen (lam (H a) (app (var 0) (pack a
    (app (var 2) (app (app (var 0) keep) coldField)))))))
    (gen (lam a (inst (var 1) N))))
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
theorem coldTyped : Has 0 [] cold (.arr O N) := Check.sound rfl
theorem closedN : N.ok 0 := by
  simp [N,H,Q,L,K,P,R,a,Ty.liftAt,Ty.ok]
theorem rigidN : rigid N := unique unsafeCarrier.1
theorem skipVar (i b) : ¬ critical N false (.var i) b :=
  fun h => h.1.1 ⟨i,rfl⟩
theorem skipO (b) : ¬ critical N false O b := by
  intro h
  have bad := rigidN O h.1
  contradiction
theorem skipBottom {Γ : List Ty} {i n b} (e : Γ[i]? = some O)
    (h : Has n Γ (var i) (.all b)) : ¬ critical N false N b := by
  cases h with
  | var u =>
    rw [e] at u
    cases u
    exact fun v => v.2.2 trivial

theorem coldSafe : ¬ atSite N false cold := by
  simp only [atSite,cold,coldField,pack,keep,upQ,call,a,contains,skipVar,skipO,
    and_false,or_false,false_or,exists_false]
  simp only [not_or,not_exists,not_and]
  all_goals repeat' first | constructor | intro b h; exact skipBottom rfl h

theorem noChain {x : Pure.Model.D} (h : answer.holds x) (seq : Nat → Pure.Model.D)
    (base : seq 0 = x) (step : ∀ i, seq i = grow (seq (i+1))) : False := by
  have chain (i) : edge codes allTags (seq (i+1)) (seq i) := by
    rw [step i]
    refine ⟨mark _,0,trivial,bot,cb,?_⟩
    rw [child _ 0 cb]
    exact .refl _
  have acc : Acc (edge codes allTags) x := h
  clear h step
  suffices ∀ i, seq i ≠ x from this 0 base
  clear base
  induction acc with
  | intro t _ ih =>
    intro i eq
    subst t
    exact ih _ (chain i) (i+1) rfl

theorem noPrefix {r f} (v : Has 0 [] r (Interaction.recursion N f))
    (seq : Nat → Pure.Model.D) (base : seq 0 = ap (Diagonal.call N cold r) (start N cold))
    (step : ∀ i, seq i = grow (seq (i+1))) : False := by
  have s := accepted closedN coldTyped coldSafe
  exact noChain (available s (passes closedN (distinct coldTyped) (fun _ => s) v
    (impossible rigidN r 0 []))) seq base step
end F17.FiniteSpecialisation.Joint
