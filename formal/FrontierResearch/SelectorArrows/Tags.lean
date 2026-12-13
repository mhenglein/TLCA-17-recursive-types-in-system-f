import FrontierResearch.SelectorArrows.Tree

/-! Exact codes use their own cut. A partial tag can expose several
keys or none. The common branch works even for an empty list. -/
namespace F17.SelectorArrows
open Pure.Model Diagonal
open Height (sub)
open Tags (ap absD constFin finAp closedAbs closedAp)
open Tags.Boundary (finId)
open ProperSubtree.Interval (compose)
open MixedSelectors (Cut Preserves Below Grows wrap finWrap wrapClosed wrapBelow evalWrap)
open FiniteSelectors (arrows inputs act arrowsClosed finArrows arrowsBelow arrowsGrows evalArrows)

abbrev Cuts := Tree → Cut

def keyed (J : List Tree) (s : Nat) (g : Cuts) (t h : D) : D := fun a =>
  (∃ i, free J i ∧ t (key i) ∧ h a) ∨
  ∃ j ∈ J, t (key (ty j)) ∧ arrows s (g j) h a

def mix (J : List Tree) (s : Nat) (g : Cuts) (t h : D) : D := fun a =>
  keyed J s g t h a ∨ (h a ∧ ∀ j ∈ J, arrows s (g j) h a)

theorem finiteList {X} (J : List Tree) (p : Tree → D → Prop)
    (q : ∀ j, FiniteAt X (p j)) : FiniteAt X (fun y => ∀ j ∈ J, p j y) := by
  induction J with
  | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
  | cons i J ih =>
    simp only [List.forall_mem_cons]
    exact both (q i) ih

theorem finMix {J s g t h} (u : ∀ j, Tags.Fin (g j)) (v : Tags.Fin t) (w : Tags.Fin h) :
    Tags.Fin (fun x => mix J s g (t x) (h x)) := by
  have k (j) := compose (finArrows (u j) s) w
  intro x a p
  rcases p with (⟨i,d,b,c⟩|⟨j,m,b,c⟩)|p
  · obtain ⟨l,r,z⟩ := both (v x (key i)) (w x a) ⟨b,c⟩
    exact ⟨l,r,fun y e => .inl (.inl ⟨i,d,z y e⟩)⟩
  · obtain ⟨l,r,z⟩ := both (v x (key (ty j))) (k j x a) ⟨b,c⟩
    exact ⟨l,r,fun y e => .inl (.inr ⟨j,m,z y e⟩)⟩
  obtain ⟨l,r,z⟩ := both (w x a) (finiteList J (fun j y => arrows s (g j) (h y) a)
    (fun j => k j x a)) p
  exact ⟨l,r,fun y e => .inr (z y e)⟩

theorem closedMix {J s g t h} (v : ∀ j, Tags.Fin (g j)) (u : ∀ j, Preserves (g j))
    (p : Closed h) : Closed (mix J s g t h) := by
  have k (j) : Closed (arrows s (g j) h) := arrowsClosed (v j) (u j) s p
  intro a b e z
  rcases z with (⟨i,d,r,m⟩|⟨j,d,r,m⟩)|⟨l,r⟩
  · exact .inl (.inl ⟨i,d,r,p e m⟩)
  · exact .inl (.inr ⟨j,d,r,k j e m⟩)
  exact .inr ⟨p e l,fun j m => k j e (r j m)⟩

theorem belowMix {J s g t h} (u : ∀ j, Below (g j)) (p : Closed h) :
    sub (mix J s g t h) h := by
  intro a z
  rcases z with (⟨_,_,_,m⟩|⟨j,_,_,m⟩)|⟨m,_⟩
  · exact m
  · exact arrowsBelow (u j) s p a m
  exact m

theorem growsMix {J s g g' t h} (u : ∀ j, Grows (g j) (g' j))
    (v : ∀ j, Tags.Fin (g' j)) (p : Closed h) : sub (mix J s g t h) (mix J s g' t h) := by
  have k (j) := arrowsGrows (u j) (v j) s p
  intro a z
  rcases z with (m|⟨j,d,r,b⟩)|⟨l,r⟩
  · exact .inl (.inl m)
  · exact .inl (.inr ⟨j,d,r,k j a b⟩)
  exact .inr ⟨l,fun j m => k j a (r j m)⟩

theorem atComponent {J : List Tree} {j} (m : j ∈ J) (s g h) :
    mix J s g (code (ty j)) h = arrows s (g j) h := by
  funext a
  apply propext
  refine ⟨?_,fun b => .inl (.inr ⟨j,m,.refl,b⟩)⟩
  rintro ((⟨i,d,b,_⟩|⟨k,_,b,c⟩)|p)
  · exact False.elim (d j m ((hit _ _).mp b).symm)
  · have e : j = k := injective ((hit _ _).mp b)
    subst k
    exact c
  exact p.2 j m

theorem atFree {J s g h t} (u : ∀ j, Below (g j)) (p : Closed h) (d : free J t) :
    mix J s g (code t) h = h :=
  funext fun a => propext ⟨belowMix u p a,fun m => .inl (.inl ⟨t,d,.refl,m⟩)⟩

def cut (J : List Tree) : Nat → Cuts
  | 0 => fun _ f _ => f .ground
  | n+1 => fun i => match i with
    | .atom s => fun f => absD (fun t => mix J s (cut J n) t (ap f t))
    | .arr a b => wrap (cut J n a) (cut J n b)

theorem finCut (J n i) : Tags.Fin (cut J n i) := by
  induction n generalizing i with
  | zero => exact fun f _ => finId f .ground
  | succ n ih =>
    cases i with
    | atom s =>
      exact fun f a => finMix (J := J) (s := s) ih (constFin (hull (dom a)))
        (finAp finId (constFin (hull (dom a)))) f (cod a)
    | arr _ b => exact finWrap (ih b)

theorem finTag (J n s f) : Tags.Fin (fun t => mix J s (cut J n) t (ap f t)) :=
  finMix (finCut J n) finId (finAp (constFin f) finId)

theorem closedCut (J n i) : Preserves (cut J n i) := by
  induction n generalizing i with
  | zero => exact fun _ _ _ _ _ z => z
  | succ n ih =>
    cases i with
    | atom s =>
      exact fun _ p => closedAbs (finTag J n s _) (fun _ _ =>
        closedMix (finCut J n) ih (closedAp p _))
    | arr a b => exact wrapClosed (finCut J n a) (finCut J n b) (ih b)

theorem smaller (J n i) : Below (cut J n i) := by
  induction n generalizing i with
  | zero => exact fun _ p a z => p (Square.greatest a) z
  | succ n ih =>
    cases i with
    | atom s =>
      intro f p a z
      apply (etaSem p a).mp
      exact belowMix (J := J) (s := s) (t := hull (dom a)) ih (closedAp p _) (cod a) z
    | arr a b => exact wrapBelow (ih a) (ih b)

theorem atArrow (J n a b f) {x} (p : Closed x) :
    ap (cut J (n+1) (.arr a b) f) x = cut J n b (ap f (cut J n a x)) :=
  evalWrap (finCut J n a) (finCut J n b) f p

theorem atSlot {J : List Tree} {j} (m : j ∈ J) (n s f) {xs : List D}
    (l : xs.length = s) (p : inputs Closed xs) :
    act (cut J (n+1) (.atom s) f) (ty j) xs =
      cut J n j (act f (ty j) (xs.map (cut J n j))) := by
  subst s
  rw [act,cut,Tags.eval (finTag J n _ _) (show Closed (code (ty j)) from Tags.cp _),
    atComponent m,evalArrows (finCut J n j) _ p]
  rfl

theorem elsewhere {J} (n s) {f t} (p : Closed f) (d : free J t) (xs) :
    act (cut J (n+1) (.atom s) f) t xs = act f t xs := by
  rw [act,cut,Tags.eval (finTag J n s f) (show Closed (code t) from Tags.cp _),
    atFree (smaller J n) (closedAp p _) d]
  rfl

end F17.SelectorArrows
