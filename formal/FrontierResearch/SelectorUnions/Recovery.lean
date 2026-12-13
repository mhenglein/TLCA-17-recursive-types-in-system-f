import FrontierResearch.SelectorUnions.Cut

/-! Recovery is at an observation-dependent depth. The argument works
also at partially applied values and at the ground observation. -/
namespace F17.SelectorUnions
open Pure.Model Diagonal ProperSubtree
open ProperSubtree.Interval (high)
open Tags (ap bot cb closedAp)

private theorem smallCod (a : Tok) : sizeOf (cod a) ≤ sizeOf a := by
  cases a <;> simp [cod] <;> omega

private theorem smallDom {a b : Tok} (m : b ∈ dom a) : sizeOf b < sizeOf a := by
  cases a with
  | ground => simp [dom] at m
  | arr us c =>
    have l : sizeOf b < sizeOf us := List.sizeOf_lt_of_mem m
    simp only [Tok.arr.sizeOf_spec]
    omega

/-- Ground also has an arrow view, with no requirements. -/
private theorem feed {f x a} (h : Closed f) (v : f a) (p : Fits x (dom a)) :
    ap f x (cod a) :=
  ⟨dom a,h (Ent.arrow (a := a) (b := .arr (dom a) (cod a))
    (fun u m => ⟨u,m,.refl⟩) .refl) v,p⟩

theorem recover (n) {f} (h : Closed f) (a : Tok) (k : sizeOf a ≤ n) (v : f a) : cut n f a := by
  induction n generalizing f a with
  | zero => cases a <;> simp at k
  | succ n ih =>
    cases a with
    | ground => exact ground _ h v
    | arr us b =>
      simp only [Tok.arr.sizeOf_spec] at k
      have enough (c : Tok) (s : sizeOf c ≤ n) :
          Fits (cut n (hull (dom c))) (dom c) :=
        fun j m => ih (closedHull _) j (Nat.le_trans (Nat.le_of_lt (smallDom m)) s) (member m)
      have sb : sizeOf b ≤ n := by omega
      have sc := Nat.le_trans (smallCod b) sb
      have y : ap f (hull us) b := ⟨us,v,fun _ z => member z⟩
      have z := feed (closedAp h _) y (enough b sb)
      right
      exact ih (closedAp (closedAp (closedAp h _) _) _) (cod (cod b))
        (Nat.le_trans (smallCod _) sc) (feed (closedAp (closedAp h _) _) z (enough (cod b) sc))

theorem recoverLimit {f} (h : Closed f) : limit (fun n => cut n f) = f := by
  funext a
  apply propext
  refine ⟨?_,fun v => ⟨sizeOf a,recover _ h a (Nat.le_refl _) v⟩⟩
  rintro ⟨n,v⟩
  exact smaller n h a v

theorem low {f} (h : Closed f) (b : ordinary f) : cut 0 f = bot := by
  have e : act f vv bot bot = bot := by
    rcases b vv validVV (by decide) bot bot cb cb with u|u|u <;> exact u
  have z : ¬ f Tok.ground := by
    intro v
    have u : act f vv bot bot .ground :=
      high (closedAp (closedAp h _) _) (high (closedAp h _) (high h v _) _) _
    rw [e] at u
    exact u
  funext a
  exact propext ⟨fun y => False.elim (z y),fun y => False.elim y⟩

theorem approximation (n) {f} (h : Closed f) (u : U f) : L (cut n f) := by
  induction n generalizing f with
  | zero => rw [low h (pair.up _ u).1]; exact pair.complete.base
  | succ n ih =>
    apply pair.down
    constructor
    · intro t o e x y v w
      rw [elsewhere n h e v w]
      exact (pair.up _ u).1 t o e x y v w
    intro x y v w p q
    rw [atK n f v w]
    exact ih (closedAp (closedAp (closedAp h _) _) _)
      ((pair.up _ u).2 _ _ (closedCut n v) (closedCut n w) (ih v p) (ih w q))

theorem coincide {f} (h : Closed f) : U f ↔ L f := by
  refine ⟨fun u => ?_,inside f⟩
  have p := pair.complete.chain _ (increasing h) (fun n => approximation n h u)
  rwa [recoverLimit h] at p

/-- Only the two inputs of F need closedness. The equivalence itself
holds for every raw value f. -/
theorem fixedPoint (f) : L f ↔ F L L f := by
  refine ⟨fun y => variance inside (Interval.refl L) f (lower improved _ y),fun y => ?_⟩
  exact pair.down _ ⟨y.1,fun x z h k u v => y.2 x z h k ((coincide h).mp u) ((coincide k).mp v)⟩

end F17.SelectorUnions
