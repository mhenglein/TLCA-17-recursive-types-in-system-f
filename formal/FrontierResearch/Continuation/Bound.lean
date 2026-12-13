import FrontierResearch.Continuation.Reflect

/-! Count four observations per ordinary successor. No bound on the
number of tests at the polymorphic argument M is needed. -/
namespace F17.Continuation
open Pure.Model F17.Stream
open Tags (bot cb)
open Positions (big bigClosed bigAp)

theorem repeatProfile {α : Type} (l : List α) (f : Nat → α) (m : ∀ i, f i ∈ l) :
    ∃ i j, i < j ∧ f i = f j := by
  suffices ∀ k, (∀ i, k ≤ i → f i ∈ l) → ∃ i j, i < j ∧ f i = f j from
    this 0 (fun i _ => m i)
  clear m
  induction l with
  | nil => intro k hk; have := hk k (Nat.le_refl _); contradiction
  | cons a l ih =>
    intro k hk
    by_cases r : ∃ i, k ≤ i ∧ f i = a
    · obtain ⟨i,u,e⟩ := r
      by_cases s : ∃ j, i < j ∧ f j = a
      · obtain ⟨j,v,d⟩ := s; exact ⟨i,j,v,e.trans d.symm⟩
      · exact ih (i+1) (fun j v => (List.mem_cons.mp (hk j (by omega))).resolve_left
          (fun d => s ⟨j,v,d⟩))
    · exact ih k (fun i u => (List.mem_cons.mp (hk i u)).resolve_left
        (fun e => r ⟨i,u,e⟩))

theorem repeatFour {r} (h : Fibre.Few r) (e : Nat → Nat → Nat → D) :
    ∃ i j, i < j ∧ ∀ u, u ≤ 1 → ∀ v, v ≤ 1 → r (e i u v) = r (e j u v) := by
  obtain ⟨l,m⟩ := h
  let pairs := l.flatMap (fun x => l.map (fun y => (x,y)))
  have hit (x y) : (r x,r y) ∈ pairs :=
    List.mem_flatMap.mpr ⟨_,m _,List.mem_map.mpr ⟨_,m _,rfl⟩⟩
  let profile (n u) := (r (e n u 0),r (e n u 1))
  obtain ⟨i,j,lt,eq⟩ := repeatProfile
    (pairs.flatMap (fun x => pairs.map (fun y => (x,y))))
    (fun n => (profile n 0,profile n 1)) (fun _ =>
      List.mem_flatMap.mpr ⟨_,hit _ _,List.mem_map.mpr ⟨_,hit _ _,rfl⟩⟩)
  refine ⟨i,j,lt,?_⟩
  intro u hu v hv
  have a : profile i u = profile j u := by
    rcases show u = 0 ∨ u = 1 by omega with rfl|rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  rcases show v = 0 ∨ v = 1 by omega with rfl|rfl
  · exact congrArg Prod.fst a
  · exact congrArg Prod.snd a

def entry (s x i j) := slice (sample (step s (store x i)) j) 1

def orbit (s : Tm) : Nat → D
  | 0 => bot
  | n+1 => step s (orbit s n)

variable {b : Ty} {z s h} (p : Six.Simple b)
  (q : Case (wrap (.all b)) (wrap (.all b)) z s h)
  (o : Ty.ok 1 b)

include p q in
theorem packed {x y} (vx : ValidAt (wrap (.all b)) x) (vy : ValidAt (wrap (.all b)) y)
    {i} (hi : i ≤ 1)
    (r : ∀ j, j ≤ 1 → Positions.R b (entry s x i j) = Positions.R b (entry s y i j)) :
    R (wrap (.all b)) (step s (store x i)) (step s (store y i)) := by
  apply assemble p q (vx.stored hi) (vy.stored hi)
  intro j hj
  have self := sampleSelf p ((vy.stored hi).step q.step) hj
  apply rebuild p self (fixed q p (vx.stored hi).closed (vy.stored hi).closed
    (defaultSlice _ _) (defaultSlice _ _) hj)
  change Positions.R b (entry s x i j) (entry s y i j)
  rw [r j hj]
  exact atOne p self

include q in
theorem valid (i) : ValidAt (wrap (.all b)) (orbit s i) := by
  induction i with
  | zero => exact ValidAt.base _
  | succ _ ih => exact ih.step q.step

include p q o

theorem distinct (i j) (lt : i < j) :
    ¬ R (wrap (.all b)) (orbit s (i+1)) (orbit s (j+1)) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j =>
      intro u
      have a := reflect q cb (stepClosed _ _) u (Nat.le_refl 1)
        big big bigClosed bigClosed (by
          intro x y _ _ _
          rw [bigAp,bigAp]
          exact Iff.rfl)
      exact response q (orbit s j) 1 (a.mp (by rw [slice,Tags.apBot,Tags.apBot]))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      exact fun r => ih j (Nat.lt_of_succ_lt_succ lt)
        (undo p q (valid q i) (valid q j) o r)

theorem impossible : False := by
  obtain ⟨i,j,lt,rows⟩ := repeatFour (Positions.few (Markers.simple p).1)
    (fun n => entry s (orbit s (n+1)))
  apply distinct p q o i j lt
  apply paired p q (valid q i) (valid q j) o
  intro t ht
  exact packed p q (valid q (i+1)) (valid q (j+1)) ht (rows t ht)

end F17.Continuation
