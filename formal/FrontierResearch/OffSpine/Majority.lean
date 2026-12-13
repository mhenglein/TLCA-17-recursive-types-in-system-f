import FrontierResearch.OffSpine.Capacity

/-! Explicit finite positive majority on the activity of three arguments. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays
open Tags (absD ap bot cb cp constFin closedAbs eval)
open Sparse (sat satFin hot)
open Tags.Boundary (finId)
open Fibre (hi)

def vote (x y z : D) : D := fun _ =>
  (sat x .ground ∧ sat y .ground) ∨ (sat x .ground ∧ sat z .ground) ∨
  (sat y .ground ∧ sat z .ground)
def majority := absD (fun x => absD (fun y => absD (vote x y)))

theorem eitherFin {x : D} {p q : D → Prop} (a : FiniteAt x p) (b : FiniteAt x q) :
    FiniteAt x (fun t => p t ∨ q t) := by
  rintro (h|h)
  · obtain ⟨s,r,w⟩ := a h
    exact ⟨s,r,fun y z => Or.inl (w y z)⟩
  obtain ⟨s,r,w⟩ := b h
  exact ⟨s,r,fun y z => Or.inr (w y z)⟩

theorem voteFin {x y z} (a : Tags.Fin x) (b : Tags.Fin y) (c : Tags.Fin z) :
    Tags.Fin (fun t => vote (x t) (y t) (z t)) :=
  fun t _ => eitherFin (both (satFin a t _) (satFin b t _))
    (eitherFin (both (satFin a t _) (satFin c t _)) (both (satFin b t _) (satFin c t _)))
theorem fstFin : Tags.Fin (fun x => absD (fun y => absD (vote x y))) :=
  fun t u => voteFin finId (constFin (hull (dom u))) (constFin (hull (dom (cod u))))
    t (cod (cod u))
theorem sndFin (x) : Tags.Fin (fun y => absD (vote x y)) :=
  fun t u => voteFin (constFin x) finId (constFin (hull (dom u))) t (cod u)
theorem lastFin (x y) : Tags.Fin (vote x y) := voteFin (constFin x) (constFin y) finId
theorem closedMajority : Closed majority :=
  closedAbs fstFin (fun x _ => closedAbs (sndFin x) (fun y _ =>
    closedAbs (lastFin x y) (fun _ _ _ _ _ v => v)))
theorem majorityAt {x y z} (a : Closed x) (b : Closed y) (c : Closed z) :
    ap (ap (ap majority x) y) z = vote x y z := by
  rw [majority,eval fstFin a,eval (sndFin _) b,eval (lastFin _ _) c]

theorem fires {j} (a : j < 3) : call ap 3 majority (probe j) ≠ bot := by
  have h : sat hi .ground := ⟨.ground,Ent.refl⟩
  apply hot (t := .ground)
  have c (i) : Closed (probe j i) := by unfold probe; split; exact cb; exact cp _
  change ap (ap (ap majority (probe j 2)) (probe j 1)) (probe j 0) _
  rw [majorityAt (c _) (c _) (c _)]
  have d : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases d with rfl|rfl|rfl <;> simp [vote,probe,h]

/-- Same operation as the negative control for the one-slot candidate.
Its main value is always bottom, so rejection must come from support. -/
def ballot : Row
  | (_,none) => bot
  | (_,some _) => majority

theorem ballotGood : good ballot := by
  rintro ⟨_,_|_⟩
  · exact cb
  exact closedMajority

theorem active {x y z} (v : vote x y z ≠ bot) :
    (x ≠ bot ∧ y ≠ bot) ∨ (x ≠ bot ∧ z ≠ bot) ∨ (y ≠ bot ∧ z ≠ bot) := by
  have a (x : D) : sat x .ground → x ≠ bot :=
    fun ⟨_,e⟩ => hot e
  have w : vote x y z .ground := Classical.byContradiction
    fun b => v (Sparse.empty fun _ h => False.elim (b h))
  rcases w with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact .inl ⟨a _ p,a _ q⟩
  · exact .inr (.inl ⟨a _ p,a _ q⟩)
  exact .inr (.inr ⟨a _ p,a _ q⟩)

theorem majorityPasses (W σ n) :
    holds W (op 3 (Ty.var 0)) (extendAt 0 Sparse.one σ) n ballot := by
  intro _ _ x a p _ _ y b q _ _ z c r
  refine ⟨always ?_,?_⟩
  · intro m
    simp only [act,ballot,Tags.apBot]
    exact ⟨fun h => h,fun _ h => False.elim h⟩
  apply ((p.2.and q.2).and r.2).imp
  intro m h i j u v
  simp only [act,ballot,majorityAt (a _) (b _) (c _)] at u v
  rcases active u with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩ <;>
    rcases active v with ⟨g,k⟩|⟨g,k⟩|⟨g,k⟩
  · exact h.1.1 i j e g
  · exact h.1.1 i j e g
  · exact h.1.2 i j f g
  · exact h.1.1 i j e g
  · exact h.1.1 i j e g
  · exact h.2 i j f k
  · exact h.1.2 i j e k
  · exact h.2 i j f k
  exact h.2 i j f k

theorem majorityFails (W σ n) : ¬ Pass 1 W σ n ballot := by
  intro h
  obtain ⟨m,w⟩ := someSide h
  obtain ⟨j,a,s,l,p⟩ := w m (Nat.le_refl _)
  have sub : keys s.length ⊆ s := fun {i} _ => p i (fires a)
  have e := (Pairs.distinct s.length).length_le_of_subset sub
  simp [keys,Probes.size] at e; omega

end F17.OffSpine.Arity
