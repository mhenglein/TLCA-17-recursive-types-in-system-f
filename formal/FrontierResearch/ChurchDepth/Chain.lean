import FrontierResearch.ChurchDepth.Transfer

/-! Each next fork uses the actual output of the preceding trace twice. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open PackageDepth (Frame Leap tower Unbounded liftOne signalAbove)
open PackageDepth.Bottom (floor initial receives)
open EarlierChoice (box)
open NestedChoices (F sample)

def level : Nat → Nat
  | 0 => initial.tag
  | n + 1 => (tower floor n).fresh

noncomputable def source (t : Nat) (q : Node) := EmptyPath.N (PackageDepth.fork t q)

def Chain (L : Node → Node → Prop) (Q : Nat → Node) :=
  L sample (Q 0) ∧ ∀ n, L (source (level n) (Q n)) (Q (n+1))

def Strict (e d : Tm) (p q : Node) :=
  trace forest e d p q ∧ ∀ k, table forest e q k → k = single p

variable {s : Ty} {e d : Tm} {Q : Nat → Node}

theorem fromSplit (h : Embeds 0 (F (box s)) s e d) :
    ∃ Q, Chain (Strict e d) Q := by
  obtain ⟨f,_,v,_⟩ := EmptyPath.carry h
  have g (p) : Strict e d p (f p) := ⟨v p,fun k => (ExactResources.costOnly h (v p) k).mp⟩
  exact ⟨fun n => Nat.rec (f sample) (fun i q => f (source (level i) q)) n,
    g sample,fun _ => g _⟩

theorem forget {L K : Node → Node → Prop} (v : Chain L Q) (u : ∀ p q, L p q → K p q) :
    Chain K Q := ⟨u _ _ v.1,fun n => u _ _ (v.2 n)⟩

theorem every (o : s.ok 0) (l : Maps (F (box s)) s e d)
    (v : Chain (trace forest e d) Q) (n) :
    EmptyPath.emptyPath (Q (n+1)) ∧ Leap (tower floor n) s (Q (n+1)) := by
  induction n with
  | zero =>
    exact l.raise (v.2 0) (liftOne o (receives (l.start (LimitedOffers.okBox o) v.1)))
  | succ n h =>
    have g := liftOne o (signalAbove h.2)
    have k := v.2 (n+1)
    rw [source,level] at k
    rw [tower]
    exact l.raise (p := PackageDepth.fork (tower floor n).fresh (Q (n+1))) k g

theorem unbounded (o : s.ok 0) (l : Maps (F (box s)) s e d)
    (v : Chain (trace forest e d) Q) : Unbounded s :=
  fun n => ⟨_,every o l v n⟩

end F17.ChurchDepth
