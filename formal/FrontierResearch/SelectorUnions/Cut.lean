import FrontierResearch.SelectorUnions.Chains
import FrontierResearch.ProperSubtree.Approx

/-! At the selector's own tag, cut both inputs and the output at the
same depth. A partial tag can carry more than one key. -/
namespace F17.SelectorUnions
open Pure.Model Diagonal
open ProperSubtree.Interval (compose high)
open Height (sub)
open Tags (ap absD bot cp finAp constFin closedAp closedAbs eval)
open Tags.Boundary (finId)

def away (t : D) := ∃ i, i ≠ K ∧ t (key i)

def step (g : D → D) (f t x y : D) : D := fun a =>
  (away t ∧ ap (ap (ap f t) x) y a) ∨ g (ap (ap (ap f t) (g x)) (g y)) a

def cut : Nat → D → D
  | 0, f => fun _ => f .ground
  | n+1, f => absD (fun t => absD (fun x => absD (step (cut n) f t x)))

theorem finStep {g f t x y} (p : Tags.Fin g) (u : Tags.Fin f) (v : Tags.Fin t)
    (w : Tags.Fin x) (s : Tags.Fin y) :
    Tags.Fin (fun z => step g (f z) (t z) (x z) (y z)) := by
  intro z a h
  rcases h with ⟨⟨i,d,r⟩,m⟩|r
  · obtain ⟨us,k,b⟩ := both (v z (key i)) (finAp (finAp (finAp u v) w) s z a) ⟨r,m⟩
    exact ⟨us,k,fun q j => .inl ⟨⟨i,d,(b q j).1⟩,(b q j).2⟩⟩
  obtain ⟨us,k,b⟩ :=
    compose p (finAp (finAp (finAp u v) (compose p w)) (compose p s)) z a r
  exact ⟨us,k,fun q j => .inr (b q j)⟩

theorem finCut (n) : Tags.Fin (cut n) := by
  induction n with
  | zero => exact fun f _ => finId f .ground
  | succ n ih =>
    exact fun f a => finStep ih finId (constFin (hull (dom a)))
      (constFin (hull (dom (cod a)))) (constFin (hull (dom (cod (cod a)))))
      f (cod (cod (cod a)))

theorem finTag (n f) : Tags.Fin (fun t => absD (fun x => absD (step (cut n) f t x))) :=
  fun t a => finStep (finCut n) (constFin f) finId (constFin (hull (dom a)))
    (constFin (hull (dom (cod a)))) t (cod (cod a))

theorem finFirst (n f t) : Tags.Fin (fun x => absD (step (cut n) f t x)) :=
  fun x a => finStep (finCut n) (constFin f) (constFin t) finId (constFin (hull (dom a))) x (cod a)

theorem finSecond (n f t x) : Tags.Fin (step (cut n) f t x) :=
  finStep (finCut n) (constFin f) (constFin t) (constFin x) finId

theorem closedCut (n) {f} (h : Closed f) : Closed (cut n f) := by
  induction n generalizing f with
  | zero => exact fun _ _ _ z => z
  | succ n ih =>
    apply closedAbs (finTag _ _)
    intro t _
    apply closedAbs (finFirst _ _ _)
    intro x _
    apply closedAbs (finSecond _ _ _ _)
    intro y _ a b e z
    exact z.imp (fun v => ⟨v.1,closedAp (closedAp (closedAp h t) x) y e v.2⟩)
      (ih (closedAp (closedAp (closedAp h t) (cut n x)) (cut n y)) e)

theorem applied (n f i) {x y} (h : Closed x) (k : Closed y) :
    act (cut (n+1) f) i x y = step (cut n) f (code i) x y := by
  rw [act,cut,eval (finTag _ _) (show Closed (code i) from cp _),
    eval (finFirst _ _ _) h,eval (finSecond _ _ _ _) k]

theorem atK (n f) {x y} (h : Closed x) (k : Closed y) :
    act (cut (n+1) f) K x y = cut n (act f K (cut n x) (cut n y)) := by
  rw [applied n f K h k]
  have a : ¬ away (code K) := by
    rintro ⟨i,d,r⟩
    exact d ((hit _ _).mp r).symm
  funext z
  simp [step,a,act]

theorem smaller (n) {f} (h : Closed f) : sub (cut n f) f := by
  induction n generalizing f with
  | zero => exact fun a u => h (Square.greatest a) u
  | succ n ih =>
    intro a u
    let t := hull (dom a)
    let x := hull (dom (cod a))
    let y := hull (dom (cod (cod a)))
    have s : sub (cut n (ap (ap (ap f t) (cut n x)) (cut n y))) (ap (ap (ap f t) x) y) :=
      (ih (closedAp (closedAp (closedAp h _) _) _)).trans
        (((sub.refl _).app (ih (closedHull _))).app (ih (closedHull _)))
    apply (etaSem h a).mp
    apply (etaSem (closedAp h t) (cod a)).mp
    apply (etaSem (closedAp (closedAp h t) x) (cod (cod a))).mp
    exact u.elim And.right (s _)

theorem elsewhere (n) {f i x y} (u : Closed f) (d : i ≠ K) (h : Closed x) (k : Closed y) :
    act (cut (n+1) f) i x y = act f i x y := by
  funext a
  apply propext
  refine ⟨((((smaller _ u).app (.refl _)).app (.refl _)).app (.refl _)) a,fun v => ?_⟩
  rw [applied n f i h k]
  exact .inl ⟨⟨i,d,.refl⟩,v⟩

theorem ground (n) {f} (u : Closed f) (v : f Tok.ground) : cut n f .ground := by
  induction n generalizing f with
  | zero => exact v
  | succ n ih =>
    right
    exact ih (closedAp (closedAp (closedAp u _) _) _)
      (high (closedAp (closedAp u _) _) (high (closedAp u _) (high u v _) _) _)

/-- The two arguments grow together. Grow the outer cut at a fixed
result, then use finite dependence to enlarge that result. -/
theorem nextCut (n) {f} (h : Closed f) : sub (cut n f) (cut (n+1) f) := by
  induction n generalizing f with
  | zero => exact fun a z => closedCut 1 h (Square.greatest a) (ground 1 h z)
  | succ n ih =>
    intro a v
    let t := hull (dom a)
    let x := hull (dom (cod a))
    let y := hull (dom (cod (cod a)))
    have e : sub (ap (ap (ap f t) (cut n x)) (cut n y))
        (ap (ap (ap f t) (cut (n+1) x)) (cut (n+1) y)) :=
      ((sub.refl _).app (ih (closedHull _))).app (ih (closedHull _))
    rcases v with u|u
    · exact .inl u
    right
    exact (finCut (n+1)).mono e (ih (closedAp (closedAp (closedAp h _) _) _) _ u)

theorem increasing {f} (h : Closed f) : Increasing (fun n => cut n f) := by
  intro i j e
  induction e with
  | refl => exact sub.refl _
  | step _ ih => exact ih.trans (nextCut _ h)

end F17.SelectorUnions
