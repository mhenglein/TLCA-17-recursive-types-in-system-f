import FrontierResearch.ArbitraryCarrier.Countable
import FrontierResearch.SharedIteration.Probes
import FrontierResearch.SharedIteration.Quantified
import FrontierResearch.ProperSubtree.Both

/-! Two different policies force an iterator to use a hidden predicate
that reaches outside its actual carrier at the bottom payload. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal FiniteSpecialisation
open Tags (initial bot cb closedAp)
open BooleanPairing.Head (pulse closedPulse lit lights left right)
open F17.Stream (liftClosed still typeFree)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem unrestricted (n) : Ready full n := ⟨fun _ _ _ => trivial,trivial⟩

open ProperSubtree in
theorem boundedExample :
    Ready Both.policy vv ∧ dominates Both.policy vv (inside Both.policy vv) (fun _ _ => False) := by
  refine ⟨⟨(Exact.repair Both.solution Both.original).1,Both.outside (differs vv).2 _⟩,
    fun _ => ⟨bot,⟨cb,basic _ _ _⟩,fun h => h⟩,?_⟩
  rintro q ⟨allowed,w,h,miss⟩ _
  exact False.elim (miss ((allowed rfl w).mpr ((Both.original w).mpr h.2)))

theorem jointLaw : iterLaw Joint.N Joint.make Joint.runI := by
  simp only [iterLaw,Algebra.foldAt,Algebra.under,(typeFree Joint.types.1).1,
    (typeFree Joint.types.2.2).1,still Joint.types.1,still Joint.types.2.2,liftClosed Joint.closedN]
  exact Joint.iterateLaw

theorem binaryLaw : iterLaw Binary.N Binary.make Binary.runI := by
  simp only [iterLaw,Algebra.foldAt,Algebra.under,(typeFree Binary.types.1).1,
    (typeFree Binary.types.2.2).1,still Binary.types.1,still Binary.types.2.2,liftClosed Binary.Guard.ok]
  exact Binary.iterateLaw

def jointPolicy := FiniteWatch.V Joint.N Joint.Probes.tests (start Joint.N Joint.make)
def binaryPolicy := Binary.Guard.V (start Binary.N Binary.make)

theorem jointReady : Ready jointPolicy Joint.N :=
  ⟨FiniteWatch.complete Joint.closedN Joint.rigidN (Joint.Probes.passes (.one (.var 5)) _),
    fun e => False.elim ((differs _).2 e)⟩

theorem binaryReady : Ready binaryPolicy Binary.N :=
  ⟨Binary.Guard.complete (Binary.Guard.passes _),Binary.Guard.available (by decide) (differs _).2 _ _⟩

theorem jointTraceLimit (A) : ¬ dominates jointPolicy Joint.N (fun _ => True) A :=
  noTraceBound Joint.closedN jointReady Joint.types.1 Joint.types.2.2 jointLaw A

/-- At the bottom argument an escaping witness exists, and an inside
witness for the same omission is impossible. -/
def escapeTest (W : Policy) (n f : Ty) (c : Tm) :=
  (∃ q, Cut W n f bot (start n c) q) ∧
  ∀ q, W n q → ¬ q.holds (start n c) → ¬ inside W n q

theorem jointEscape : escapeTest jointPolicy Joint.N (P a) Joint.make := by
  constructor
  · have o : (iterator Joint.N (P a)).ok 0 := by
      exact ⟨by simp [P,a,Ty.ok,Ty.liftAt],Ty.up Joint.closedN _,by simp [Ty.ok]⟩
    exact iterCut Joint.closedN jointLaw (jointReady.typed o Joint.types.2.2) jointReady.permit cb
      ⟨closedAp (closedRaw _ _) _,Joint.Probes.passes (.one (.var 5)) _⟩
  intro q permitted missing sub
  obtain pass|⟨i,mem,trial⟩ := permitted rfl
  · exact missing pass
  obtain ⟨oi,ne⟩ := Joint.Probes.allowed i mem
  have pass := (sub _ ⟨closedPulse i,trial⟩).2
  have h : Tags.ap (Tags.ap (pulse i) (code i)) bot = bot :=
    pass _ oi Tags.tiny (fun e => False.elim (ne e)) bot cb (basic _ _ _)
  have b := lights i
  rw [lit,h] at b
  exact b

theorem binaryEscape : escapeTest binaryPolicy Binary.N (Binary.F a) Binary.make := by
  constructor
  · have o : (iterator Binary.N (Binary.F a)).ok 0 := by
      exact ⟨by simp [Binary.F,R,bit,sel,a,Ty.ok],Ty.up Binary.Guard.ok _,by simp [Ty.ok]⟩
    exact iterCut Binary.Guard.ok binaryLaw (binaryReady.typed o Binary.types.2.2) binaryReady.permit cb
      ⟨closedAp (closedRaw _ _) _,Binary.Guard.passes _⟩
  intro q permitted missing sub
  rcases permitted.2 rfl with pass|trial|trial
  · exact missing pass
  · exact Binary.Guard.dark (i := left) (FiniteSelectors.shape 0).1
      (Binary.Guard.available (by decide) (by decide) _ _)
      (sub _ ⟨closedPulse _,trial⟩).2 (lights _)
  · exact Binary.Guard.dark (i := right) (FiniteSelectors.shape 1).1
      (Binary.Guard.available (by decide) (by decide) _ _)
      (sub _ ⟨closedPulse _,trial⟩).2 (lights _)

end F17.ArbitraryCarrier
