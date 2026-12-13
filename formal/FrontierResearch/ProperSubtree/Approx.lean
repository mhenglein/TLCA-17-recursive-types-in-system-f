import FrontierResearch.ProperSubtree.Interval

/-! Approximate only at the I tag. A partial tag need not determine a
unique closed type, so use a positive observation and a union of outputs. -/
namespace F17.ProperSubtree.Interval
open Pure.Model Diagonal
open Height (sub)
open Tags (ap absD bot cb cp finAp constFin closedAp closedAbs eval)
open Tags.Boundary (finId)

def away (t : D) := ∃ i, i ≠ I ∧ t (key i)

def step (g : D → D) (f t x : D) : D := fun a =>
  (away t ∧ ap (ap f t) x a) ∨ g (ap (ap f t) (g x)) a

def cut : Nat → D → D
  | 0, f => fun _ => f .ground
  | n+1, f => absD (fun t => absD (step (cut n) f t))

theorem compose {g u} (p : Tags.Fin g) (v : Tags.Fin u) : Tags.Fin (fun x => g (u x)) := by
  intro x a h
  obtain ⟨us,m,s⟩ := p (u x) a h
  obtain ⟨vs,c,k⟩ := many (p := u) (v x) us m
  exact ⟨vs,c,fun y d => s _ (k y d)⟩

theorem finStep {g f t x} (p : Tags.Fin g) (u : Tags.Fin f) (v : Tags.Fin t) (w : Tags.Fin x) :
    Tags.Fin (fun y => step g (f y) (t y) (x y)) := by
  intro y a h
  rcases h with ⟨⟨i,d,r⟩,m⟩|r
  · obtain ⟨us,k,b⟩ := both (v y (key i)) (finAp (finAp u v) w y a) ⟨r,m⟩
    exact ⟨us,k,fun z j => .inl ⟨⟨i,d,(b z j).1⟩,(b z j).2⟩⟩
  obtain ⟨us,k,b⟩ := compose p (finAp (finAp u v) (compose p w)) y a r
  exact ⟨us,k,fun z j => .inr (b z j)⟩

theorem finCut (n) : Tags.Fin (cut n) := by
  induction n with
  | zero => exact fun f _ => finId f .ground
  | succ n ih =>
    exact fun f a => finStep ih finId (constFin (hull (dom a)))
      (constFin (hull (dom (cod a)))) f (cod (cod a))

theorem finTag (n f) : Tags.Fin (fun t => absD (step (cut n) f t)) :=
  fun t a => finStep (finCut n) (constFin f) finId (constFin (hull (dom a))) t (cod a)

theorem finArg (n f t) : Tags.Fin (step (cut n) f t) :=
  finStep (finCut n) (constFin f) (constFin t) finId

theorem closedCut (n) {f} (h : Closed f) : Closed (cut n f) := by
  induction n generalizing f with
  | zero => exact fun _ _ _ z => z
  | succ n ih =>
    apply closedAbs (finTag _ _)
    intro t _
    apply closedAbs (finArg _ _ _)
    intro x _ a b e z
    exact z.imp (fun v => ⟨v.1,closedAp (closedAp h t) x e v.2⟩)
      (ih (closedAp (closedAp h t) (cut n x)) e)

theorem applied (n f i) {x} (h : Closed x) :
    act (cut (n+1) f) i x = step (cut n) f (code i) x := by
  rw [act,cut,eval (finTag _ _) (show Closed (code i) from cp _),eval (finArg _ _ _) h]

theorem atI (n f) {x} (h : Closed x) :
    act (cut (n+1) f) I x = cut n (act f I (cut n x)) := by
  rw [applied n f I h]
  have a : ¬ away (code I) := by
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
    have s : sub (cut n (ap (ap f t) (cut n x))) (ap (ap f t) x) :=
      (ih (closedAp (closedAp h _) _)).trans ((sub.refl _).app (ih (closedHull _)))
    apply (etaSem h a).mp
    apply (etaSem (closedAp h t) (cod a)).mp
    exact u.elim And.right (s _)

theorem elsewhere (n) {f i x} (u : Closed f) (d : i ≠ I) (h : Closed x) :
    act (cut (n+1) f) i x = act f i x := by
  funext a
  apply propext
  refine ⟨(((smaller _ u).app (.refl _)).app (.refl _)) a,fun v => ?_⟩
  rw [applied n f i h]
  exact .inl ⟨⟨i,d,.refl⟩,v⟩

theorem high {f} (u : Closed f) (h : f Tok.ground) (x) : ap f x .ground :=
  ⟨[],u (Square.greatest _) h,by simp [Fits]⟩

theorem ground (n) {f} (u : Closed f) (v : f Tok.ground) : cut n f .ground := by
  induction n generalizing f with
  | zero => exact v
  | succ n ih =>
    right
    exact ih (closedAp (closedAp u _) _) (high (closedAp u _) (high u v _) _)

/-- Pointwise recovery. The domain of the second arrow and the result
are strictly smaller. The ground token needs a separate argument. -/
theorem recover (n) {f} (h : Closed f) (a : Tok) (k : sizeOf a ≤ n) (v : f a) : cut n f a := by
  induction n generalizing f a with
  | zero => cases a <;> simp at k
  | succ n ih =>
    cases a with
    | ground => exact ground _ h v
    | arr us b =>
      have y : ap f (hull us) b := ⟨us,v,fun _ z => member z⟩
      right
      cases b with
      | ground =>
        exact ground n (closedAp (closedAp h _) _) (high (closedAp h _) y _)
      | arr vs c =>
        simp only [Tok.arr.sizeOf_spec] at k
        apply ih (closedAp (closedAp h _) _) c (by omega)
        refine ⟨vs,y,?_⟩
        intro j m
        have r := List.sizeOf_lt_of_mem m
        exact ih (closedHull vs) j (by omega) (member m)

end F17.ProperSubtree.Interval
