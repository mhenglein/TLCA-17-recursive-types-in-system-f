import FrontierResearch.OffSpine.Capacity

/-! Choose a controlling mask separately in each copy. The finite
union of all the input exceptions still has a uniform constant bound. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays Transfer
open Sparse (Live liveZero Single Major sat satFin satHot force)
open Tags (bot cb ap)
open Rows (same)
open Ty (var)

variable (d : Nat)
structure Mask (n : Stage) (x y : F) : Prop where
  cl : closed y
  fin : smooth y
  letter : Single y
  upper : Major x y
  ok : Live (cap d) n y

def Safe (q : Can) (n : Stage) (x : F) :=
  Live q n x ∧ (q = (cap d) → ∃ y, Mask d n x y)

theorem safeZero' (q n) : Safe d q n zero :=
  ⟨liveZero _ _,fun _ => ⟨zero,fun _ _ _ _ => cb,fun _ _ {_} _ => Tags.constFin _,
    fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩,⟨start,always fun _ _ _ _ _ _ => same _⟩,liveZero _ _⟩⟩

def Answer (q : Can) : Pred where
  mem _ n x := Safe d q n x
  botMem _ := safeZero' d q
  mono := by
    rintro _ _ _ _ _ _ b ⟨v,y⟩
    refine ⟨fun l e => v l (move b e),fun h => ?_⟩
    obtain ⟨z,g⟩ := y h
    exact ⟨z,{g with ok := fun l e => g.ok l (move b e)}⟩

variable {d}

theorem together {k} {p : Nat → Nat → Prop} (h : ∀ a < k, Soon (p a)) :
    Soon fun m => ∀ a < k, p a m := by
  induction k with
  | zero => exact always fun _ _ o => False.elim (Nat.not_lt_zero _ o)
  | succ k ih =>
    apply ((ih (fun a v => h a (by omega))).and (h k (by omega))).imp
    intro m r a v
    by_cases e : a = k
    · exact e.symm ▸ r.2
    exact r.1 a (by omega)

theorem allMajor {k} {x y : Nat → F} (h : ∀ a < k, Major (x a) (y a)) :
    ∃ b : Stage, Soon fun m => ∀ i ∉ b.sets m, ∀ j < k, ∀ e l, Valid e →
      Rows.Below (x j (m,some i) e l) (y j (m,some i) e l) := by
  induction k with
  | zero => exact ⟨start,always fun _ _ _ _ o => False.elim (Nat.not_lt_zero _ o)⟩
  | succ k ih =>
    obtain ⟨b,r⟩ := ih (fun a v => h a (by omega))
    obtain ⟨s,t⟩ := h k (by omega)
    refine ⟨join b s,(r.and t).imp ?_⟩
    intro m g i v j e
    by_cases q : j = k
    · subst j; exact g.2 i (fun o => v (List.mem_append_right _ o))
    exact g.1 i (fun o => v (List.mem_append_left _ o)) j (by omega)

def select (j : Nat → Nat) (x : Nat → F) : F
  | (_,none), _, _ => bot
  | (m,some i), e, l => sat (x (j m) (m,some i) e l)

theorem selectLive {j : Nat → Nat} {x : Nat → F} {n}
    (p : ∀ m, j m < count d) (a : ∀ i < count d, Live (cap d) n (x i)) :
    Live (cap d) n (select j x) := by
  intro r v e l c h
  refine ⟨always fun _ => ⟨fun t => t,fun _ t => False.elim t⟩,?_⟩
  have w := together (k := count d)
    (p := fun i m => Small (count d) (fun t => run (x i) e l (m,some t) ≠ bot))
    (fun i u => (a i u r v e l c h).2)
  apply w.imp
  intro m g
  obtain ⟨s,o,b⟩ := g _ (p m)
  exact ⟨s,o,fun i u => b i (satHot u)⟩

theorem applyAt (k : Nat) (f : F) (x : Nat → F) j e l :
    call app k f x j e l = call ap k (f j e l) (fun i => x i j e l) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => exact ih _

theorem combine {n f x X W σ} (p : Pass d W σ n f)
    (a : ∀ i < count d, Mask d n (x i) (X i)) :
    Mask d n (call app (count d) (lift f) x) (select (Classical.choose (strictSide p)) X) := by
  let j := Classical.choose (strictSide p)
  obtain ⟨b,g,r⟩ := Classical.choose_spec (strictSide p)
  change Mask d n _ (select j X)
  refine ⟨?_,?_,?_,?_,selectLive g (fun i e => (a i e).ok)⟩
  · rintro ⟨m,_|i⟩ e l _
    · exact cb
    exact fun _ _ _ u => u
  · rintro ⟨m,_|i⟩ l z h
    · exact Tags.constFin _
    exact satFin ((a _ (g m)).fin _ _ h)
  · intro m
    obtain ⟨k,u⟩ := (a _ (g m)).letter m
    exact ⟨k,fun i e l l' z => congrArg sat (u i e l l' z)⟩
  obtain ⟨t,h⟩ := allMajor (k := count d) (x := x) (y := X) (fun i e => (a i e).upper)
  refine ⟨join b t,(r.and h).imp ?_⟩
  intro m u i o e l v
  rw [applyAt,select]
  apply force
  intro eq
  apply u.1 i (fun y => o (List.mem_append_left _ y))
  have z := u.2 i (fun y => o (List.mem_append_right _ y)) _ (g m) e l v
  rw [eq] at z
  exact Sparse.empty z

theorem curried {U τ q k n f} (h : ∀ m, n ≤ m → ∀ x : Nat → F,
    (∀ a < k, sound (some q) (x a) ∧ Safe d q m (x a)) →
    Safe d q m (call app k f x)) :
    rel U (op k (var 0)) (ext 0 (Answer d q) τ) (some q) n f := by
  induction k generalizing f n with
  | zero => exact h n (stay _) (fun _ => zero) (fun _ e => False.elim (Nat.not_lt_zero _ e))
  | succ k ih =>
    intro v e l r y c a
    have u := leaf e; subst v
    apply ih
    intro m z x g
    have w := h m (move r z) (put x k y) (by
      intro j b
      by_cases v : j = k
      · subst j; rw [put,if_pos rfl]
        exact ⟨c,(Answer d q).mono (here (some q)) z a⟩
      rw [before (r := x) (k := k) y j (by omega)]
      exact g j (by omega))
    have extCall (f : F) (l) (a : l ≤ k) :
        call app l f (put x k y) = call app l f x := by
      induction l generalizing f with
      | zero => rfl
      | succ l t =>
        rw [call,before (r := x) (k := k) y l (by omega),t _ (by omega)]; rfl
    rw [call,put,if_pos rfl] at w
    exact (extCall (app f y) k (Nat.le_refl _)) ▸ w

theorem liftOp {q n f W σ} (p : holds W (op (count d) (var 0)) (extendAt 0 q σ) n f)
    (U τ) : rel U (op (count d) (var 0)) (ext 0 (Answer d q) τ) (some q) n (lift f) := by
  apply curried
  intro m r x h
  refine ⟨?_,?_⟩
  · intro l g e t b u
    have eq : run (call app (count d) (lift f) x) e t =
        call act (count d) f (fun i => run (x i) e t) := by
      funext j; rw [run,applyAt,atSlot]; rfl
    rw [eq]
    exact passAll (later (move r g) p) _ (fun a v =>
      ⟨fun _ => (h a v).1.1 _ _ _, (h a v).2.1 _ g e t b u⟩)
  intro eq; subst q
  have w (a : Nat) : ∃ X, a < count d → Mask d m (x a) X := by
    by_cases v : a < count d
    · obtain ⟨X,u⟩ := (h a v).2.2 rfl; exact ⟨X,fun _ => u⟩
    exact ⟨zero,fun u => False.elim (v u)⟩
  exact ⟨_,combine (d := d) (n := m) (x := x) (X := fun a => Classical.choose (w a))
    (W := W) (σ := σ) (f := f) (later r p) (fun a => Classical.choose_spec (w a))⟩

end F17.OffSpine.Arity
