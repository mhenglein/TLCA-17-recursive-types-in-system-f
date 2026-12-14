import FrontierResearch.EarlierChoice.Support

/-! A certificate for disjointness would encode all sets of bit strings by bit strings. -/
namespace F17.EarlierChoice
open SwappedModels (add front next head tail)
open ExactResources (Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports supports offerSupport oneSupply zeroSupply addSupply)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf Node Jty)
open MarkedObservations (member fitsMembers)
open FiniteSpecialisation.Relative (T a)
open LimitChoices.Iteration (M alg)
open ChoiceUnions (Tree World Tip Mark persistent Pair policy separate combine label
  reaches here below last chain ready later variance fromHere same included arr)
variable {p q : Pair} {R : Type} [Cost R]

open ExactResources (Counts naturals counted)
open ChoiceUnions (worlds nodes combined)
variable {A : Type} {U V : Pair → Prop}

abbrev Address := Bool × Nat × Bool × World × Node

theorem countAddr : Counts Address := by
  have h : Counts Bool := ⟨Bool.toNat,by intro i j;cases i <;> cases j <;> simp⟩
  exact counted h (counted naturals (counted h (counted worlds nodes)))

def bits (X : View) (b : Bool) (w : World) (x : Node) :=
  if b then X.now x else X.thenAt w x

theorem sameBits {X Y : View} (h : ∀ b w x, bits X b w x = bits Y b w x) : X = Y := by
  have e : X.now = Y.now := funext (fun x => h true none x)
  have f : X.thenAt = Y.thenAt := funext (fun w => funext (h false w))
  cases X;cases Y;congr

def code (p : Pair) (s : ListV) (i : Address) :=
  let x := s i.2.1
  bits (if i.1 then x else layer p x) i.2.2.1 i.2.2.2.1 i.2.2.2.2

theorem reads {s t} (e : code p s = code q t) : agrees p q s := by
  intro n
  have v : s n = t n := sameBits (fun b i z => congrFun e (true,n,b,i,z))
  have w : layer p (s n) = layer q (t n) := sameBits (fun b i z => congrFun e (false,n,b,i,z))
  rwa [← v] at w

theorem noSmall (h : ∀ p, separate p → Cert p separate) : False := by
  classical
  let s (p : Pair) : ListV :=
    if u : separate p then Classical.choose (h p u) else fun _ => always
  apply ChoiceUnions.noRecord countAddr (fun p => code p (s p))
  intro p q hp _ e
  have v := reads e
  unfold s at v
  rw [dif_pos hp] at v
  exact Classical.choose_spec (h p hp) q v

end F17.EarlierChoice
