import FrontierResearch.Positions.Relation
import FrontierResearch.Lattice.Selection

/-! A token records finitely many requests at each position, and
eventually records none. Concatenation of requests computes intersection
of the corresponding principal values. -/
namespace F17.Axes
open Pure.Model
open Tags (point cp token)

def req : Nat → Tok → List Tok
  | 0, a => dom a
  | i+1, a => req i (cod a)

theorem later {a b} (h : Ent a b) (i) : Fits (hull (req i b)) (req i a) := by
  induction i generalizing a b with
  | zero => exact (view h).1
  | succ _ ih => exact ih (view h).2

theorem groundEmpty (i) : req i .ground = [] := by
  induction i with
  | zero => rfl
  | succ _ ih => exact ih

theorem single (i j) : req i (token j) = if i = j then [.ground] else [] := by
  induction i generalizing j with
  | zero => cases j <;> rfl
  | succ i ih =>
    cases j with
    | zero => exact groundEmpty i
    | succ j => simpa only [req,token,cod,Nat.succ.injEq] using ih j

theorem requestsTop (i a) :
    point (token i) a ↔ hull (req i a) .ground := by
  induction i generalizing a with
  | zero =>
    exact ⟨fun e => (view e).1 _ (by simp [token,dom]),fun h =>
      Ent.arrow (a := token 0) (b := a) (by
        intro u m
        have : u = .ground := by simpa [token,dom] using m
        subst u
        obtain ⟨v,m,e⟩ := h
        exact ⟨v,m,e⟩) (Square.greatest _)⟩
  | succ i ih =>
    exact ⟨fun e => (ih (cod a)).mp (view e).2,fun h =>
      Ent.arrow (a := token (i+1)) (b := a) (by simp [token,dom]) ((ih (cod a)).mpr h)⟩

def merge : Tok → Tok → Tok
  | .ground, b => b
  | .arr us a, b => .arr (us ++ dom b) (merge a (cod b))

theorem merged (i a b) : req i (merge a b) = req i a ++ req i b := by
  induction i generalizing a b with
  | zero => cases a <;> simp [merge,req,dom]
  | succ i ih =>
    cases a with
    | ground => simp [merge,groundEmpty]
    | arr => exact ih _ _

theorem common (a b) : Ent a (merge a b) ∧ Ent b (merge a b) := by
  cases a with
  | ground => exact ⟨Square.greatest _,.refl⟩
  | arr us a =>
    have h := common a (cod b)
    exact ⟨.arrow (fun _ m => ⟨_,List.mem_append_left _ m,.refl⟩) h.1,
           .arrow (fun _ m => ⟨_,List.mem_append_right _ m,.refl⟩) h.2⟩

/-- An empty prefix of length k. -/
def delay : Nat → Tok → Tok
  | 0, a => a
  | k+1, a => .arr [] (delay k a)

theorem delayEnt {a b} (k) (h : Ent a b) : Ent (delay k a) (delay k b) := by
  induction k with
  | zero => exact h
  | succ k ih => exact .arrow (by simp [delay,dom]) ih

theorem delayGround (k) : Ent (delay k .ground) .ground := by
  induction k with
  | zero => exact .refl
  | succ k ih => exact .arrow (by simp [delay,dom]) ih

theorem joinView {a b} (f : Fits (hull (dom b)) (dom a)) (c : Ent (cod a) (cod b)) :
    Ent a b := by
  refine .arrow ?_ c
  intro u m
  obtain ⟨v,r,e⟩ := f u m
  exact ⟨v,r,e⟩

theorem split {k us a b} (l : Ent (delay k (.arr us .ground)) b)
    (r : Ent (delay k (.arr [] a)) b) : Ent (delay k (.arr us a)) b := by
  induction k generalizing b with
  | zero => exact joinView (view l).1 (view r).2
  | succ k ih => exact joinView (view l).1 (ih (view l).2 (view r).2)

theorem skip (k a) : delay k (.arr [] a) = delay (k+1) a := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (Tok.arr []) ih

theorem atDepth (k a i) : req (k+i) (delay k a) = req i a := by
  induction k with
  | zero => simp [delay]
  | succ k ih => rw [Nat.succ_add]; exact ih

end F17.Axes
