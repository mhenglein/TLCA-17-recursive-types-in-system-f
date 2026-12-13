import FrontierResearch.FiniteSelectors.Law
import FrontierResearch.ProperSubtree.Both

/-! The empty list, a ternary selector and interaction with arity zero. -/
namespace F17.FiniteSelectors.Boundary
open Pure.Model Diagonal
open Tags (bot cb ap absD cp closedAbs eval constFin tiny initial)
open Tags.Boundary (finId)
open Square (joinD combine)

theorem emptyMix (s g t h) : mix [] s g t h = h := by
  funext a
  apply propext
  refine ⟨?_,fun m => .inr ⟨m,by simp⟩⟩
  rintro ((⟨_,_,_,m⟩|⟨j,v,_⟩)|⟨m,_⟩)
  · exact m
  · simp at v
  exact m

theorem emptyCut (n s) {f} (p : Closed f) : cut [] (n+1) s f = f := by
  funext a
  apply propext
  change mix [] s _ _ _ (cod a) ↔ f a
  rw [emptyMix]
  exact etaSem p a

/-- An intersection with no uncut input would pass ground at bottom
when J is empty. The actual common branch does not. -/
theorem emptyControl (s) (g : Cuts) :
    (∀ j ∈ ([] : List Nat), arrows s (g j) bot .ground) ∧ ¬ mix [] s g bot bot .ground :=
  ⟨by simp,by rw [emptyMix]; exact fun h => h⟩

def first := absD (fun _ => absD (fun x => absD (fun _ => absD (fun _ => x))))
def last := absD (fun _ => absD (fun _ => absD (fun _ => absD (fun x => x))))

theorem cont : Tags.Fin (fun x => absD (fun _ => absD (fun _ => x))) :=
  fun x a => finId x (cod (cod a))

theorem closedFirst : Closed first :=
  closedAbs (constFin _) (fun _ _ => closedAbs cont (fun _ p =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => p))))

theorem onFirst (t) {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    ap (ap (ap (ap first (code t)) x) y) z = x := by
  rw [first,eval (constFin _) (show Closed (code t) from cp _),eval cont a,
    eval (constFin _) b,eval (constFin _) c]

theorem onLast (t) {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    ap (ap (ap (ap last (code t)) x) y) z = z := by
  rw [last,eval (constFin _) (show Closed (code t) from cp _),eval (constFin _) a,
    eval (constFin _) b,eval finId c]

theorem firstPasses (W) : holds W (sel 3) initial first := by
  intro t _ q _ x a u y b _ z c _
  rw [onFirst t a b c]
  exact u

theorem lastPasses (W) : holds W (sel 3) initial last := by
  intro t _ q _ x a _ y b _ z c u
  rw [onLast t a b c]
  exact u

/-- The failed union test still works if both O and I are restricted.
Only the fresh outer tag needs all candidates. -/
theorem unionFailure (J) :
    (Q J 3).holds first ∧ (Q J 3).holds last ∧ ¬ (Q J 3).holds (joinD first last) := by
  refine ⟨(original _ _ _).mpr (firstPasses _),(original _ _ _).mpr (lastPasses _),?_⟩
  intro u
  obtain ⟨t,o,_,d⟩ := fresh J vv
  have a : Closed (code I) := cp _
  have b : Closed (code vv) := cp _
  have h := (original J 3 _).mp u t o ProperSubtree.Selector.options (outside d _)
    (code I) a (show ProperSubtree.Selector.options.holds (code I) from .inr (.inl rfl))
    bot cb (.inl rfl) (code vv) b (.inr (.inr rfl))
  rw [combine,combine,combine,combine,onFirst t a cb b,onLast t a cb b] at h
  have x : joinD (code I) (code vv) (key I) := .inl .refl
  have y : joinD (code I) (code vv) (key vv) := .inr .refl
  rcases h with e|e|e
  · exact (show bot (key I) from e ▸ x)
  · rw [e,hit] at y
    exact (by decide : I ≠ vv) y
  · rw [e,hit] at x
    exact (by decide : vv ≠ I) x

def observation := Tok.arr [] (.arr [.ground] (.arr [] (.arr [] .ground)))
def keyOnly (J) (g : Cuts) (f : D) := absD (fun t => keyed J 3 g t (ap f t))

theorem keyLoss (J) :
    first observation ∧ (∀ g, ¬ keyOnly J g first observation) ∧
      cut J (sizeOf observation) 3 first observation := by
  have v : first observation := member (show Tok.ground ∈ [Tok.ground] by simp)
  refine ⟨v,?_,recover J _ 3 closedFirst _ (Nat.le_refl _) v⟩
  intro g
  have z (a) : ¬ hull [] a := by simp [hull]
  rintro (⟨_,_,h,_⟩|⟨_,_,h,_⟩) <;> exact z _ h

/-- A value of the zero-input literal under the new policy. At S₃
it returns the first ternary projection. At all other codes it is bottom. -/
def pulse := absD (fun t a => t (key (sel 3)) ∧ first a)

theorem finPulse : Tags.Fin (fun t a => t (key (sel 3)) ∧ first a) :=
  fun t a => both (finId t (key (sel 3))) (constFin first t a)

theorem closedPulse : Closed pulse :=
  closedAbs finPulse (fun _ _ _ _ e z => ⟨z.1,closedFirst e z.2⟩)

theorem onPulse : ap pulse (code (sel 3)) = first := by
  rw [pulse,eval finPulse (show Closed (code (sel 3)) from cp _)]
  funext a
  simp

theorem offPulse {t} (d : t ≠ sel 3) : ap pulse (code t) = bot := by
  rw [pulse,eval finPulse (show Closed (code t) from cp _)]
  funext a
  simp [d,bot]

theorem pulseTest (W : Policy) :
    holds W (sel 0) initial pulse ↔ ∀ q, W (sel 3) q → q.holds first := by
  constructor
  · intro p q h
    rw [← onPulse]
    exact p _ (shape 3).1 q h
  intro p t _ q k
  change q.holds (ap pulse (code t))
  by_cases d : t = sel 3
  · subst t
    rw [onPulse]
    exact p q k
  rw [offPulse d]
  exact q.base

/-- Even at zero the other coordinates matter. The previous solution
for O allowed {bottom} at S₃ and rejects the same closed value. -/
theorem cross (J) : ((Q J 0).holds pulse ↔ 3 ∈ J) ∧ ¬ ProperSubtree.Both.Q.holds pulse := by
  have b : ¬ tiny.holds first := by
    intro p
    change first = bot at p
    exact (show bot observation from p ▸ (keyLoss J).1)
  rw [original,pulseTest,ProperSubtree.Both.original]
  constructor
  · constructor
    · intro p
      apply Classical.byContradiction
      intro d
      apply b
      have u : free J (sel 3) := by
        intro j m e
        have y : 3 = j := injective e
        exact d (y.symm ▸ m)
      exact p _ (outside u tiny)
    intro m q k
    exact (k 3 m rfl _).mpr (unionFailure J).1
  intro p
  exact b ((pulseTest _).mp p tiny (ProperSubtree.Both.outside (by decide) _))

end F17.FiniteSelectors.Boundary
