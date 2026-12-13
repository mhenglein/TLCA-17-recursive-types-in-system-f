import FrontierResearch.MixedSelectors.Arrows

/-! A raw tag may have no visible key. Keep a token with no key test
when both cuts provide it. This preserves finite positive dependence. -/
namespace F17.MixedSelectors
open Pure.Model Diagonal
open Height (sub)
open Tags (ap absD constFin finAp closedAbs closedAp)
open Tags.Boundary (finId)
open ProperSubtree.Interval (compose)

abbrev Cuts := Slot → Cut

def keyed (s : Slot) (g : Cuts) (t h : D) : D := fun a =>
  (∃ i, free i ∧ t (key i) ∧ h a) ∨
  ∃ j, t (key (ty j)) ∧ arrows s (g j) h a

def mix (s : Slot) (g : Cuts) (t h : D) : D := fun a =>
  keyed s g t h a ∨ (arrows s (g .one) h a ∧ arrows s (g .two) h a)

theorem finMix {s g t h} (u : ∀ j, Tags.Fin (g j)) (v : Tags.Fin t) (w : Tags.Fin h) :
    Tags.Fin (fun x => mix s g (t x) (h x)) := by
  have k (j) := compose (finArrows (u j) s) w
  intro x a p
  rcases p with (⟨i,d,b,c⟩|⟨j,b,c⟩)|p
  · obtain ⟨l,r,m⟩ := both (v x (key i)) (w x a) ⟨b,c⟩
    exact ⟨l,r,fun y z => .inl (.inl ⟨i,d,m y z⟩)⟩
  · obtain ⟨l,r,m⟩ := both (v x (key (ty j))) (k j x a) ⟨b,c⟩
    exact ⟨l,r,fun y z => .inl (.inr ⟨j,m y z⟩)⟩
  obtain ⟨l,r,m⟩ := both (k .one x a) (k .two x a) p
  exact ⟨l,r,fun y z => .inr (m y z)⟩

theorem closedMix {s g t h} (v : ∀ j, Tags.Fin (g j)) (u : ∀ j, Preserves (g j))
    (p : Closed h) : Closed (mix s g t h) := by
  have k (j) : Closed (arrows s (g j) h) := arrowsClosed (v j) (u j) s p
  intro a b e z
  rcases z with (⟨i,d,r,m⟩|⟨j,r,m⟩)|⟨l,r⟩
  · exact .inl (.inl ⟨i,d,r,p e m⟩)
  · exact .inl (.inr ⟨j,r,k j e m⟩)
  exact .inr ⟨k .one e l,k .two e r⟩

theorem belowMix {s g t h} (u : ∀ j, Below (g j)) (p : Closed h) :
    sub (mix s g t h) h := by
  intro a z
  rcases z with (⟨_,_,_,m⟩|⟨j,_,m⟩)|⟨m,_⟩
  · exact m
  · exact arrowsBelow (u j) s p a m
  exact arrowsBelow (u .one) s p a m

theorem growsMix {s g g' t h} (u : ∀ j, Grows (g j) (g' j))
    (v : ∀ j, Tags.Fin (g' j)) (p : Closed h) : sub (mix s g t h) (mix s g' t h) := by
  have k (j) := arrowsGrows (u j) (v j) s p
  intro a z
  rcases z with (m|⟨j,r,m⟩)|⟨l,r⟩
  · exact .inl (.inl m)
  · exact .inl (.inr ⟨j,r,k j a m⟩)
  exact .inr ⟨k .one a l,k .two a r⟩

theorem atComponent (s g h j) :
    mix s g (code (ty j)) h = arrows s (g j) h := by
  funext a
  apply propext
  refine ⟨?_,fun m => .inl (.inr ⟨j,.refl,m⟩)⟩
  rintro ((⟨i,d,b,_⟩|⟨k,b,m⟩)|p)
  · exact False.elim (d j ((hit _ _).mp b).symm)
  · have e : j = k := unique ((hit _ _).mp b)
    subst k
    exact m
  cases j
  · exact p.1
  · exact p.2

theorem atFree {s g h t} (u : ∀ j, Below (g j)) (p : Closed h) (d : free t) :
    mix s g (code t) h = h :=
  funext fun a => propext ⟨belowMix u p a,fun m => .inl (.inl ⟨t,d,.refl,m⟩)⟩

def cut : Nat → Cuts
  | 0 => fun _ f _ => f .ground
  | n+1 => fun s f => absD (fun t => mix s (cut n) t (ap f t))

theorem finCut (n s) : Tags.Fin (cut n s) := by
  induction n generalizing s with
  | zero => exact fun f _ => finId f .ground
  | succ n ih =>
    exact fun f a => finMix (s := s) ih (constFin (hull (dom a)))
      (finAp finId (constFin (hull (dom a)))) f (cod a)

theorem finTag (n s f) : Tags.Fin (fun t => mix s (cut n) t (ap f t)) :=
  finMix (finCut n) finId (finAp (constFin f) finId)

theorem closedCut (n s) : Preserves (cut n s) := by
  induction n generalizing s with
  | zero => exact fun _ _ _ _ _ z => z
  | succ n ih =>
    exact fun _ p => closedAbs (finTag n s _) (fun _ _ =>
      closedMix (finCut n) ih (closedAp p _))

theorem smaller (n s) : Below (cut n s) := by
  induction n generalizing s with
  | zero => exact fun _ p a z => p (Square.greatest a) z
  | succ n ih =>
    intro f p a z
    apply (etaSem p a).mp
    exact belowMix (s := s) (t := hull (dom a)) ih (closedAp p _) (cod a) z

theorem atSlot (n s j f) {x y} (p : Closed x) (q : Closed y) :
    act s (cut (n+1) s f) (ty j) x y =
      cut n j (act s f (ty j) (cut n j x) (cut n j y)) := by
  rw [act,cut,Tags.eval (finTag n s f) (show Closed (code (ty j)) from Tags.cp _),
    atComponent,evalArrows (finCut n j) s _ p q]
  rfl

theorem elsewhere (n s) {f t} (p : Closed f) (d : free t) (x y) :
    act s (cut (n+1) s f) t x y = act s f t x y := by
  rw [act,cut,Tags.eval (finTag n s f) (show Closed (code t) from Tags.cp _),
    atFree (smaller n) (closedAp p _) d]
  rfl

end F17.MixedSelectors
