import FrontierResearch.FreshField.Trace

/-! The prohibited trace is syntactic. Producing such a trace from
the law at Live.ctor remains an ordinary argument in the note. -/
namespace F17.FiniteSpecialisation.Joint.Fresh
open Tm Pure.Model Diagonal
open Tags (ap bot cp cb)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

-- Under p, s, an unused slot, v₀ and d₀. The type variable is Y.
def input := app (Algebra.under shadow) (var 0)
def literalCall (f u q : Tm) :=
  app (app (app (inst (var 1) (N.liftAt 0)) f) u) q
def link (u v : Tm) : Prop := ∃ f q, Conv (app u input) (literalCall f v q)
def Calls (r : Tm) : Prop :=
  ∃ u : Nat → Tm, u 0 = Algebra.foldAt r ∧ ∀ i, link (u i) (u (i+1))

def ξ := push (code (other N)) (coded (base N))
def ρ := push bot (push step Stream.Raw.empty)
theorem typesOk : Valid ξ := (valid _).pushD (cp _)
theorem termsOk : Valid ρ := (Stream.Raw.valid.pushD (watch.closed _ _)).pushD cb

theorem lift (m) : val (Algebra.under m) ξ ρ = raw N m := by
  unfold Algebra.under raw ξ ρ
  rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]

def result (u) := ap (val u ξ ρ) w
theorem follows {u v} (h : link u v) : result u = grow (result v) := by
  obtain ⟨f,q,c⟩ := h
  have eq := sound c typesOk termsOk
  have tn : tag (N.liftAt 0) ξ = code N := by
    unfold ξ
    rw [← insert_zero,tagUp,packed (legalBase _),literal closedN]
  change ap (val u ξ ρ) (ap (val (Algebra.under shadow) ξ ρ) bot) =
    ap (ap (ap (ap step (tag (N.liftAt 0) ξ)) (val f ξ ρ)) (val v ξ ρ)) (val q ξ ρ) at eq
  rw [lift,tn,atN (closedVal _ typesOk termsOk) (closedVal _ typesOk termsOk)
    (closedVal _ typesOk termsOk)] at eq
  exact eq

theorem noCalls {r} (hr : Has 0 [] r (RType N)) : ¬ Calls r := by
  rintro ⟨u,first,next⟩
  refine noTrace hr (fun i => result (u i)) ?_ (fun i => follows (next i))
  rw [first,result]
  simp only [Algebra.foldAt,val,lift]
  rfl

-- One edge is possible. It is the indefinite repetition that fails.
def tailCall := Algebra.foldAt Probes.control
def exampleBody := literalCall (lam N (var 0)) tailCall (var 0)
def headCall := lam N (exampleBody.liftAt 0)
def ctx := [P N,RAlg N a,P N,P (other N),.arr (other N) N]
theorem oneEdge :
    Has 1 ctx input N ∧ Has 1 ctx headCall (.arr N a) ∧ Has 1 ctx tailCall (.arr N a) ∧
    link headCall tailCall :=
  ⟨Check.sound rfl,Check.sound rfl,Check.sound rfl,_,_,Conv.beta N (exampleBody.liftAt 0) input⟩

end F17.FiniteSpecialisation.Joint.Fresh
