import FrontierResearch.Layered.Probe

/-! Restrict two disjoint sets of type instances. The label is an arrow
and N starts with a quantifier. -/
namespace F17.Layered
open Pure.Model
open Tags (ap bot cb cp codes closedAp extendAt initial Can Assignment)
open Diagonal (code coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def w := input N Live.ctor

def chosen (d) := Diagonal.extra Tags.tiny (probe d)

/-- A test can use any fixed closed lower handler that passes at the
private instances. It need not be a definable term. -/
structure Sample where
  value : D
  live : value ≠ bot
  legal : Closed value
  passes : ∀ d, low (H a) (extendAt 0 (name (large d)) seed) value

def reader : Sample := ⟨read,readLive,readClosed,fun _ => readPass _ _⟩

namespace Sample
variable (sample : Sample)
include sample

def withOutput (v : D) : Policy := fun t i d q =>
  (i = 1 → ∃ z, t = stamp z ∧ d = large z ∧ ∀ y, y ≠ sample.value → q.holds y) ∧
  (t = N → name d = name N ∧ (q.holds v ∨ ∃ z, q.holds (probe z)))

theorem allowProbe (v d) : sample.withOutput v N 0 N (chosen d) :=
  ⟨fun e => by contradiction,fun _ => ⟨rfl,.inr ⟨d,.inr rfl⟩⟩⟩

theorem silent {v t i d q z} (p : sample.withOutput v t i d q) (ne : d ≠ large z) :
    run (probe z) (codes.get i) (code t) = bot := by
  rw [picks,if_neg]
  intro h
  obtain ⟨y,e,u,_⟩ := p.1 h.1
  have eq := inj (e.symm.trans h.2)
  subst y
  exact ne u

def diagnostic : Can := ⟨fun x => x ≠ sample.value,Ne.symm sample.live⟩

theorem outside (v t) : ¬ holds (sample.withOutput v) N initial seed (probe t) := by
  intro h
  have p : sample.withOutput v (stamp t) 1 (large t) sample.diagnostic :=
    ⟨fun _ => ⟨t,rfl,rfl,fun _ e => e⟩,by intro e; contradiction⟩
  have bad := h _ (stampOk t) _ _ _ p _ sample.legal (sample.passes t) bot cb (basic _ _ _ _)
  rw [picks,if_pos ⟨rfl,rfl⟩,give sample.legal cb] at bad
  exact bad rfl

theorem separateAt {m t} (p₀ : Has 0 [] m (.arr t N)) :
    separates (sample.withOutput (input N m)) N m := by
  intro i d q p sub
  obtain ⟨e,c⟩ := p.2 rfl
  rw [e]
  refine ⟨lowerInput p₀,?_⟩
  rcases c with b | ⟨z,h⟩
  · exact b
  exact False.elim (sample.outside _ z (sub _ (probeClosed z) h))

theorem allowOther (v q) : sample.withOutput v (Diagonal.other N) 0 (.var 0) q :=
  ⟨fun e => by contradiction,fun e => False.elim ((Diagonal.differs N).2 e)⟩

end Sample

theorem lowFixed {π} (v : Named π) : lowCan N π = name N := by
  induction v with
  | nil => rfl
  | cons _ _ ih => exact Eq.trans rfl ih

theorem Sample.readyAt (sample : Sample) {x} (pass : holds (sample.withOutput x) N initial seed x) : ready (sample.withOutput x) := by
  intro τ σ π l v t u
  obtain ⟨d,e⟩ := describe v t
  refine ⟨d,e,fun h => by contradiction,?_⟩
  intro eq
  have et := rigidN t ⟨u,τ,l,eq⟩
  subst t
  refine ⟨e.trans (lowFixed v),.inl ?_⟩
  change holds (sample.withOutput x) N σ π x
  rw [fixed closedN (sample.withOutput x) σ π initial seed]
  exact pass

def withOutput := reader.withOutput
def diagnostic := reader.diagnostic

theorem allowProbe (v d) : withOutput v N 0 N (chosen d) := reader.allowProbe v d
theorem silent {v t i d q z} (p : withOutput v t i d q) (ne : d ≠ large z) :
    run (probe z) (codes.get i) (code t) = bot := reader.silent p ne
theorem outside (v t) : ¬ holds (withOutput v) N initial seed (probe t) := reader.outside v t
theorem separateAt {m t} (p₀ : Has 0 [] m (.arr t N)) :
    separates (withOutput (input N m)) N m := reader.separateAt p₀
theorem allowOther (v q) : withOutput v (Diagonal.other N) 0 (.var 0) q := reader.allowOther _ _
theorem readyAt {x} (pass : holds (withOutput x) N initial seed x) : ready (withOutput x) :=
  reader.readyAt pass

-- The original live constructor and original choice of description.
def W := withOutput w

theorem chosenOK (d) : W N 0 N (chosen d) := allowProbe _ _
theorem direct {t i d q} (p : W t i d q) :
    run (probe d) (codes.get i) (code t) = bot := silent p (notLarge d)
theorem probeFails (t) : ¬ holds W N initial seed (probe t) := outside _ _
theorem separation : separates W N Live.ctor := separateAt Live.typed
theorem free (q) : W (Diagonal.other N) 0 (.var 0) q := allowOther _ _
theorem readyOf (pass : holds W N initial seed w) : ready W := readyAt pass

end F17.Layered
