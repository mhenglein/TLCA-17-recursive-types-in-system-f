import FrontierResearch.HLevels.Raw

/-! Close the mixed inputs under nonempty directed unions of graphs.
No common bound on the ranks or even a common top constructor is required. -/
namespace F17.HLevels.Mixed
open Pure.Model Diagonal
open Tags (ap bot cb closedAp initial)
open Height (sub)
open LayerRecovery (composeD onRequest action)
open LimitChoices.Iteration (M wrap typed)
open CarrierAmplification (request closedRequest menu fits)

variable {ι : Type}

def directed (x : ι → D) :=
  Nonempty ι ∧ ∀ i j, ∃ k, sub (x i) (x k) ∧ sub (x j) (x k)
def union (x : ι → D) : D := fun a => ∃ i, x i a

theorem stage {x : ι → D} (d : directed x) {us} (p : Fits (union x) us) :
    ∃ i, Fits (x i) us := by
  induction us with
  | nil => obtain ⟨i⟩ := d.1; exact ⟨i,by simp [Fits]⟩
  | cons a us ih =>
    obtain ⟨i,u⟩ := p a List.mem_cons_self
    obtain ⟨j,v⟩ := ih (fun b h => p b (List.mem_cons_of_mem _ h))
    obtain ⟨k,l,r⟩ := d.2 i j
    refine ⟨k,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl | t
    · exact l _ u
    exact r _ (v _ t)

theorem continuous {x : ι → D} (d : directed x) {f} (h : Tags.Fin f) :
    f (union x) = union (fun i => f (x i)) := by
  funext a
  apply propext
  constructor
  · intro e
    obtain ⟨us,p,q⟩ := h _ _ e
    obtain ⟨i,w⟩ := stage d p
    exact ⟨i,q _ w⟩
  rintro ⟨i,e⟩
  exact h.mono (x := x i) (fun _ u => ⟨i,u⟩) e

theorem preserved {j p : D} (b : Ty) (cj : Closed j) (cp : Closed p)
    (h : ∀ x, Closed x → HLevels.fixed (ap j x)) :
    ap (raw I (action.map M M rebuild)) (request b j p) = request b j p := by
  have e : composeD (raw I rebuild) j = j :=
    (Tags.absEq h).trans (Tags.eta cj)
  have t : Closed (tag M (coded (base I))) := closedTag _ (valid _)
  exact (onRequest b t t (closedRaw _ rebuild) cj cp).trans (by rw [e])

inductive Tree : D → Prop
  | bottom : Tree bot
  | level (n : Nat) (v : D) : Closed v → Tree (ap (raw I (store n)) v)
  | node (b : Ty) (j p : D) : Closed j → Closed p →
      (∀ x, Closed x → Tree (ap j x)) → Tree (ap (raw I wrap) (request b j p))
  | limit {ι : Type} (x : ι → D) : directed x → (∀ i, Tree (x i)) → Tree (union x)

theorem validTree {y} (h : Tree y) : Closed y ∧ HLevels.fixed y := by
  induction h with
  | bottom => exact ⟨cb,empty⟩
  | level n _ c => exact ⟨closedAp (closedRaw _ _) _,encoded n c⟩
  | node b j p cj cp _ ih =>
    refine ⟨closedAp (closedRaw _ _) _,?_⟩
    unfold HLevels.fixed
    rw [rawRebuild (closedRequest _ _ _),preserved b cj cp (fun x c => (ih x c).2)]
  | limit x d _ ih =>
    constructor
    · rintro _ _ e ⟨i,t⟩
      exact ⟨i,(ih i).1 e t⟩
    have r : Tags.Fin (ap (raw I rebuild)) := Tags.finAp (Tags.constFin _) Tags.Boundary.finId
    exact (continuous d r).trans (congrArg union (funext fun i => (ih i).2))

theorem recover {j p : D} (b) (cj : Closed j) (cp : Closed p)
    (g : ∀ x, Closed x → Tree (ap j x)) :
    ap (raw I out) (ap (raw I wrap) (request b j p)) = request b j p :=
  (rawOut (closedRequest _ _ _)).trans (preserved b cj cp fun x c => (validTree (g x c)).2)

theorem choice {b j p W} (o : Ty.ok 0 b) (a : menu W wrap out) (cj : Closed j) (cp : Closed p)
    (g : ∀ x, Closed x → Tree (ap j x)) :
    holds W M initial (ap (raw I wrap) (request b j p)) ↔ fits W M b j p := by
  rw [← CarrierAmplification.access o a cj cp]
  constructor
  · intro v
    have s := CarrierAmplification.program a (fun _ u => u.2.2.2) outHas _
      (closedAp (closedRaw _ _) _) v
    rwa [recover b cj cp g] at s
  exact CarrierAmplification.program a (fun _ u => u.2.2.1) typed _ (closedRequest _ _ _)

end F17.HLevels.Mixed
