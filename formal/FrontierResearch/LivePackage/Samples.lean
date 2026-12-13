import FrontierResearch.LivePackage.Failure

/-! A necessary condition for any constructor, with arbitrary closed
samples that produce a signal at inspect. The fixed live constructor
satisfies the condition for *every* such finite test. -/
namespace F17.FiniteSpecialisation.Joint.Live
open Pure.Model Diagonal Height
open Tags (ap absD bot cb cp closedAp closedAbs finAp constFin eval initial)
open Tags.Boundary (finId)
open Joins (identity ci)
open Growth (union unionFin)
open OpenQueries (keyTy point pointClosed pointOk idAt bounds merge above noLoop noSignal
  good combine visit scan visits finVisit finScan closedVisit closedScan outer inner typesA typesB va vb tagN)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

open ProperSubtree
open BooleanPairing.Head (pulse closedPulse lights)

def policy (xs : Samples) (v : Pure.Model.D) : Policy :=
  fun t q => t = N → q.holds v ∨ ∃ x ∈ xs, q.holds x

theorem freePolicy (xs v) : free (policy xs v) := fun _ _ d _ e => False.elim (d e)

theorem complete {xs v} (p : holds (policy xs v) N initial v) :
    accepts (policy xs v) (policy xs v) := by
  intro τ σ legalτ h t e
  by_cases b : ∃ j, t = Ty.var j
  · obtain ⟨j,rfl⟩ := b
    exact h j e
  rw [rigidN t ⟨b,τ,legalτ,e⟩]
  left
  change holds (policy xs v) N σ v
  rw [fixed closedN _ _ initial]
  exact p

theorem inspectPass (xs v) :
    holds (policy xs v) (H a) (Tags.extendAt 0 Tags.tiny initial) Active.inspect := by
  intro q h p
  rw [Active.inspect,eval (finVisit _ _) h]
  have idTiny (x) (c : Closed x) (u : Tags.tiny.holds x) : Tags.tiny.holds (ap identity x) := by
    rw [idAt c]
    exact u
  exact p keyTy pointOk Tags.tiny (freePolicy _ _ _ pointOk (differs _).2 _)
    _ ci idTiny _ ci idTiny bot cb (basic _ _ _)

def watch (xs : Samples) (l : List Ty) : Joins.Observation where
  test j := ∀ x ∈ xs, ∃ i ∈ l, Active.lit i (ap j x)
  finite := by
    intro f p z
    induction xs with
    | nil => exact fun _ => ⟨[],by simp [Fits],by simp⟩
    | cons x xs ih =>
      simp only [List.forall_mem_cons]
      refine both ?_ ih
      rintro ⟨i,u,s⟩
      obtain ⟨us,r,h⟩ := finAp (finAp (finAp p (constFin x))
        (constFin (code i))) (constFin Active.inspect) z .ground s
      exact ⟨us,r,fun y a => ⟨i,u,h y a⟩⟩

theorem separates {xs l v} (g : good l) (d : ∀ x ∈ xs, detectable l x) :
    (watch xs l).separates (policy xs v) N v := by
  intro q b j _ test m
  rcases b rfl with h|⟨x,u,h⟩
  · exact h
  obtain ⟨i,r,s⟩ := test x u
  obtain ⟨o,ne⟩ := g i r
  have e : ap (ap (ap j x) (code i)) Active.inspect = bot :=
    m _ (d x u).1 h i o Tags.tiny (freePolicy _ _ _ o ne _)
      Active.inspect Active.closedInspect (inspectPass _ _)
  rw [Active.lit,e] at s
  exact False.elim s

theorem necessary {xs l c r f} (g : good l) (d : ∀ x ∈ xs, detectable l x)
    (hr : Has 0 [] r (Interaction.recursion N f)) (law : Algebra.Law N c r) :
    ¬ holds (policy xs (start N c)) N initial (start N c) := by
  intro p
  have avail := freePolicy xs (start N c) keyTy pointOk (differs _).2
  have ok : (watch xs l).test identity := by
    intro x u
    rw [idAt (d x u).1]
    exact (d x u).2
  exact (watch xs l).criterion closedN (avail _) p
    (ProperSubtree.typed (complete p) (avail Tags.tiny) hr)
    ok (separates g d) law

theorem fails {xs l} (g : good l) (d : ∀ x ∈ xs, detectable l x) :
    ¬ holds (policy xs w) N initial w :=
  escapes (freePolicy _ _) (fun _ h => h rfl) g d

theorem bothLists {l} (g : good l) :
    ¬ holds (FiniteWatch.V N l w) N initial w ∧ ¬ holds (Active.W l w) N initial w := by
  constructor
  · apply escapes (W := FiniteWatch.V N l w) (xs := l.map pulse) (fun _ _ d _ e => False.elim (d e)) _ g
    · intro x u
      obtain ⟨i,v,rfl⟩ := List.mem_map.mp u
      exact ⟨closedPulse i,i,v,(sub.refl _).app (fun _ a => False.elim a) _ (lights i)⟩
    intro q h
    rcases h rfl with b|⟨i,u,b⟩
    · exact .inl b
    exact .inr ⟨_,List.mem_map.mpr ⟨i,u,rfl⟩,b⟩
  apply escapes (W := Active.W l w) (xs := l.map Active.beacon) (fun _ _ d _ e => False.elim (d e)) _ g
  · intro x u
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp u
    exact ⟨Active.closedBeacon i,i,v,Active.signal i⟩
  intro q h
  rcases h rfl with b|⟨i,u,b⟩
  · exact .inl b
  exact .inr ⟨_,List.mem_map.mpr ⟨i,u,rfl⟩,b⟩

theorem control :
    Has 0 [] ctor (.arr (P N) N) ∧ Has 0 [] decode (.arr N (P N)) ∧
    Has 0 [] runI (.all (.arr (K a) (.arr N a))) ∧
    Conv read (Tm.var 0) ∧ Conv fold rhs ∧ holds full N initial w ∧
    ∀ l, good l → ¬ holds (FiniteWatch.V N l w) N initial w ∧
      ¬ holds (Active.W l w) N initial w :=
  ⟨typed,types.2.1,types.2.2,recover,iterate,
    normal typed N bot cb (basic _ _ _),fun _ => bothLists⟩

end F17.FiniteSpecialisation.Joint.Live
