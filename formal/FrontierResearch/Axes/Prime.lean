import FrontierResearch.Axes.Tokens

/-! Recover positions from the order of closed values. A nonempty,
proper meet-prime contains a minimal one at some requested position. -/
namespace F17.Axes
open Pure.Model
open Tags (bot cb point cp token)
open Square (subsetD)
open Positions (big)

def cap (x y : D) : D := fun a => x a ∧ y a
theorem closedCap {x y} (u : Closed x) (v : Closed y) : Closed (cap x y) :=
  fun _ _ e a => ⟨u e a.1,v e a.2⟩
theorem eqOfBoth {x y} (a : subsetD x y) (b : subsetD y x) : x = y :=
  funext fun t => propext ⟨a t,b t⟩
theorem subPoint {x : D} (c : Closed x) {a} (h : x a) : subsetD (point a) x :=
  fun _ e => c e h

structure Prime (u : D) : Prop where
  closed : Closed u
  live : ∃ a, u a
  proper : ¬ u .ground
  prime : ∀ x y, Closed x → Closed y → subsetD (cap x y) u → subsetD x u ∨ subsetD y u

theorem byMerge {u : D} (c : Closed u) (l : ∃ a, u a) (p : ¬ u .ground)
    (m : ∀ a b, u (merge a b) → u a ∨ u b) : Prime u := by
  refine ⟨c,l,p,?_⟩
  intro x y cx cy sub
  by_cases e : subsetD x u
  · exact Or.inl e
  right
  intro b v
  apply Classical.byContradiction
  intro bad
  apply e
  intro a t
  have h := common a b
  exact (m a b (sub _ ⟨cx h.1 t,cy h.2 v⟩)).resolve_right bad

/-- At i the input must contain the ground token. -/
def Q (i) := point (token i)

/-- At i the input must be nonempty. -/
def E (i : Nat) : D := fun a => req i a ≠ []

theorem primeQ (i) : Prime (Q i) := by
  apply byMerge (cp _) ⟨_,Ent.refl⟩ (Tags.noGround i)
  intro a b e
  simp only [requestsTop,merged,hull] at e ⊢
  obtain ⟨v,r,z⟩ := e
  exact (List.mem_append.mp r).elim (fun h => .inl ⟨v,h,z⟩) (fun h => .inr ⟨v,h,z⟩)

theorem has (i j) : E i (token j) ↔ i = j := by
  simp only [E,single]
  split <;> simp_all

theorem primeE (i) : Prime (E i) := by
  apply byMerge _ ⟨_,(has _ _).mpr rfl⟩ (fun h => h (groundEmpty i))
  · intro a b h
    by_cases r : req i a = []
    · exact Or.inr (fun v => h (by rw [merged,r,v]; rfl))
    · exact Or.inl r
  · intro a b r m eq
    apply m
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v h
    obtain ⟨_,j,_⟩ := later r i v h
    rw [eq] at j
    contradiction

theorem headTail {u} (p : Prime u) {k us a} (w : u (delay k (.arr us a))) :
    u (delay k (.arr us .ground)) ∨ u (delay (k+1) a) := by
  rw [← skip]
  have h := p.prime _ _ (cp (delay k (.arr us .ground))) (cp (delay k (.arr [] a)))
    (fun _ r => p.closed (split r.1 r.2) w)
  exact h.elim (fun e => .inl (e _ Ent.refl)) (fun e => .inr (e _ Ent.refl))

theorem locate {u} (p : Prime u) (a k) (w : u (delay k a)) :
    ∃ i, u (token (k+i)) ∧ E i a := by
  cases a with
  | ground => exact False.elim (p.proper (p.closed (delayGround _) w))
  | arr us a =>
    rcases headTail p w with m|m
    · cases us with
      | nil =>
        rw [skip] at m
        exact False.elim (p.proper (p.closed (delayGround _) m))
      | cons v vs =>
        have e : Ent (.arr (v::vs) .ground) (token 0) :=
          .arrow (fun t _ => ⟨.ground,by simp [token,dom],Square.greatest t⟩) .refl
        have eq : delay k (token 0) = token k := by
          clear w m
          induction k with
          | zero => rfl
          | succ _ ih => exact congrArg (Tok.arr []) ih
        have h := p.closed (delayEnt k e) m
        rw [eq] at h
        exact ⟨0,h,by simp [E,req,dom]⟩
    · obtain ⟨i,r,e⟩ := locate p a (k+1) m
      exact ⟨i+1,by rwa [show k+(i+1) = k+1+i by omega],e⟩

theorem supported {u} (p : Prime u) {a} (w : u a) : ∃ i, u (token i) ∧ E i a := by
  simpa using locate p a 0 w

theorem contains {u} (p : Prime u) : ∃ i, subsetD (Q i) u := by
  obtain ⟨a,t⟩ := p.live
  obtain ⟨i,r,_⟩ := supported p t
  exact ⟨i,subPoint p.closed r⟩

theorem maximal {u i} (p : Prime u) (h : ∀ j, subsetD (Q j) u → i = j) : subsetD u (E i) := by
  intro a w
  obtain ⟨j,e,v⟩ := supported p w
  rw [h j (subPoint p.closed e)]
  exact v

end F17.Axes
