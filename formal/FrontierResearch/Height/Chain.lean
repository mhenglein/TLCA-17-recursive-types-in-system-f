import FrontierResearch.Height.Transfer

/-! The ascending chain of constant predecessors. The union exists in
the raw model. Membership of the union in a type is a separate question. -/
namespace F17.Height
open Pure.Model Tags
open Tags.Boundary (finId)
open Square (obs)

def constP (v : D) := absD (fun _ => absD (fun _ => v))

theorem constClosed {v} (h : Closed v) : Closed (constP v) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => h))

theorem constAt (z v i) {b} (h : Closed b) : see z (constP v) i b = v := by
  rw [see,constP,eval (constFin _) (z.valid i),eval (constFin _) h]

theorem constFinP : Tags.Fin constP :=
  fun x a => finId x (cod (cod a))

def next (C v : D) := ap C (constP v)

def chain (C : D) : Nat → D
  | 0 => bot
  | i+1 => next C (chain C i)

def limit (C : D) : D := fun a => ∃ n, chain C n a

theorem nextFin (C) : Tags.Fin (next C) := finAp (constFin _) constFinP

theorem inc (C i) : sub (chain C i) (chain C (i+1)) := by
  induction i with
  | zero => exact fun _ e => False.elim e
  | succ i ih => exact fun _ a => (nextFin C).mono ih a

theorem grow {i j} (h : i ≤ j) (C) : sub (chain C i) (chain C j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (inc _ _)

theorem chainClosed {C} (g : Closed C) (i) : Closed (chain C i) := by
  cases i with
  | zero => exact cb
  | succ => exact closedAp g _

theorem limitClosed {C} (g : Closed C) : Closed (limit C) := by
  rintro a b e ⟨i,h⟩
  exact ⟨i,chainClosed g i e h⟩

theorem atOneStage {C us} (r : Fits (limit C) us) : ∃ i, Fits (chain C i) us := by
  induction us with
  | nil => exact ⟨0,by simp [Fits]⟩
  | cons a us ih =>
    obtain ⟨i,s⟩ := r a List.mem_cons_self
    obtain ⟨j,k⟩ := ih (fun b h => r b (List.mem_cons_of_mem _ h))
    refine ⟨max i j,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|m
    · exact grow (Nat.le_max_left i j) _ _ s
    · exact grow (Nat.le_max_right i j) _ _ (k _ m)

theorem fixed (C) : next C (limit C) = limit C := by
  funext a
  apply propext
  constructor
  · intro h
    obtain ⟨us,g,k⟩ := nextFin C _ a h
    obtain ⟨i,w⟩ := atOneStage g
    exact ⟨i+1,k _ w⟩
  · rintro ⟨_|i,h⟩
    · exact False.elim h
    exact (nextFin C).mono (x := chain C i) (fun _ t => ⟨i,t⟩) h

theorem chainPass {z W C t σ} (h : holds z W (.arr (P t) t) σ C)
    (g : Closed C) (n) : holds z W t σ (chain C n) := by
  induction n with
  | zero => exact basic _ _ _ _
  | succ i ih =>
    apply h _ (constClosed (chainClosed g i))
    intro k _ c b hb _
    rw [weaken]
    change holds z W t σ (see z (constP (chain C i)) k b)
    rwa [constAt _ _ _ hb]

end F17.Height
