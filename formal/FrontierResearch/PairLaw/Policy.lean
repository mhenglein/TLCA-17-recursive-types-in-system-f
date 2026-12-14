import FrontierResearch.PairLaw.Typing

namespace F17.Layered.PairLaw
open Pure.Model
open Tags (Can Assignment codes ap bot cb cp closedAp)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open CombinedCalls (trial)
open Paired (pair apart mark Trial reportAt)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def upper (q : Can) : Binary := ⟨fun _ y => q.holds y,q.base⟩
def initial : Relations := fun _ => upper Tags.tiny

def marked := mark (large a) 0
def exceptional (j : Nat) : Column :=
  fun r => if r = j+1 then Cofinal.total else name (large a)

def policy (c : Tm) : Policy := fun t i d e q =>
  Eventually d e ∧
  (i = 0 ∨ ∃ j, i = j+2 ∧ t = marked ∧ d = name (large a) ∧ e = exceptional j ∧
    ∀ x, x ≠ FixedPrefix.Separation.read → q.holds bot (pair FixedPrefix.Separation.read x)) ∧
  (t = N → (d = name N ∧ e = uniform (name N) ∧ q.holds (lowInput c) (input N c)) ∨
    ∃ j, q.holds bot ((trial j).probe 0))

def Member (c : Tm) :=
  holds (policy c) N initial seed init (lowInput c) (input N c)

theorem free (c q) : policy c (Diagonal.other N) 0 (name a) (uniform (name a)) q :=
  ⟨⟨0,fun _ _ => rfl⟩,.inl rfl,fun e => False.elim ((Diagonal.differs N).2 e)⟩

theorem privateCase (c j) :
    policy c marked (j+2) (name (large a)) (exceptional j) (upper apart) := by
  refine ⟨⟨j+2,fun r hr => if_neg (Nat.ne_of_gt (show j+1 < r from hr))⟩, .inr ⟨j,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · exact fun _ ne => Paired.accepted.mpr ne
  · intro e
    contradiction

/-- Upper identity imposes no restriction on the lower component. -/
theorem outside (c j x) :
    ¬ holds (policy c) N initial seed init x ((trial j).probe 0) := by
  intro h
  have extra : test (H a) (more (exceptional j) init) FixedPrefix.Separation.read :=
    fun r => FixedPrefix.Separation.passes (exceptional j r) seed
  have bad := h _ (stampOk _) _ _ _ _ (privateCase c j)
    _ FixedPrefix.Separation.sample.legal (FixedPrefix.Separation.passes _ _) extra bot cb
    (by intro x _ _ _ y _ _; rw [run,Tags.apBot,Tags.apBot]; exact apart.base)
  rw [Trial.picks,if_pos ⟨rfl,rfl⟩,reportAt FixedPrefix.Separation.sample.legal cb] at bad
  exact Paired.accepted.mp bad rfl

/-- At a compound instance the canonical choice needs membership
only when its structural code is N. Rigidity makes that instance literal. -/
theorem readyAt {c} (p : Member c) : ready (policy c) := by
  intro τ σ π δ l ev t u
  obtain ⟨i,h⟩ := ev
  refine ⟨⟨i,?_⟩, .inl rfl,?_⟩
  · intro r b
    rw [interp,h r b]
  intro eq
  have et := rigidN t ⟨u,τ,l,eq⟩
  subst t
  exact .inl ⟨rfl,rfl,p⟩

end F17.Layered.PairLaw
