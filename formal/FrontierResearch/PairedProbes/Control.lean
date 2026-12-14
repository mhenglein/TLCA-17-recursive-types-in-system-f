import FrontierResearch.PairedProbes.Choice

namespace F17.Layered.Paired
open Pure.Model
open Tags (ap absD bot cb cp codes closedAp closedAbs constFin eval finAp initial Can extendAt)
open Tags.Boundary (finId)
open Diagonal (code key coded base valid)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Choice
open Stream.Raw (empty)
open ReplyFinite.Pointwise (env good equal)
open ReplyRange (assignment tags)
open FixedPrefix.Separation (sample use)

def replace (b : Bool) (s : Env) : Env := fun i => if i = 4 then child b else s i

theorem replaceGood {π ζ s} (v : Good π ΓD ζ s) (b) : Good π ΓD ζ (replace b s) := by
  refine ⟨v.g,?_,v.l,?_⟩
  · intro i
    unfold replace
    split
    · exact childClosed _
    exact v.r _
  intro i t e
  unfold replace
  split
  · rename_i h
    subst i
    cases e
    exact passes _ _
  exact v.p _ _ e

theorem pointwise : Tags.val reply tags (replace true env) = ReplyFinite.handler := by
  rw [evaluate good.g (replaceGood good true).r true rfl,if_pos rfl]
  apply Eq.trans _ equal
  apply Cofinal.unchanged (k := 4) (by rfl)
  exact fun i h => if_neg h

theorem outside :
    ReplyArguments.Copies reply ReplyFinite.sample a a ∧
    ¬ Cofinal.Via reply (H a) ∧
    ¬ ∃ u, Conv reply u ∧ Has 4 ΓD u (H a) ∧ FixedPrefix.masked 9 10 u = true := by
  have v := replaceGood good true
  refine ⟨⟨a,a,_,_,v,rfl,pointwise⟩,fun p => Cofinal.separate p v pointwise,?_⟩
  rintro ⟨u,e,h,p⟩
  obtain ⟨j,f⟩ := Cofinal.chooseFresh v.l
  have r := FixedPrefix.without v f h p rfl
  rw [← Tags.sound e v.g v.r,pointwise] at r
  exact Cofinal.fails _ _ _ r

theorem prefixOK : Good (add (name a) (add (name a) seed)) ΓK empty empty :=
  ⟨ce,ce,fun _ => ⟨0,trivial,rfl⟩,fun _ _ _ => Tags.basic _ _ _ _⟩

theorem previousTest : FixedPrefix.Required reply sample := by
  refine ⟨a,a,empty,empty,prefixOK,rfl,fun t _ => ?_⟩
  have v : Good (add (name (large t)) (add (name a) (add (name a) (add (name a) seed))))
      ΓD ReplyGrowth.tags empty :=
    ⟨ReplyGrowth.valid,ce,(ReplyArguments.good t a (name a) (name a)).l,
      fun _ _ _ => Tags.basic _ _ _ _⟩
  have k := replaceGood v false
  refine ⟨a,_,_,k,rfl,⟨fun _ => rfl,?_⟩,?_⟩
  · intro i
    exact if_neg (by omega)
  rw [evaluate k.g k.r false rfl,if_neg (by decide)]
  rfl

theorem failsAt {d B ζ s T} :
    ¬ Extends reply d B ζ s T 0 sample.value := by
  rintro ⟨Z,ζ',s',_,_,_,sn,eq⟩
  apply sample.live
  rw [← eq,reply,Tags.val,Tags.val,Tags.val]
  change ap (ap (s' 4) (codes.get 0)) _ = _
  rw [sn,Tags.apBot]

theorem excludedTest : ¬ Required reply := by
  rintro ⟨d,B,ζ,s,_,_,k⟩
  exact failsAt (k (large d) 0 _ sample.legal (sample.passes d))

end Choice

theorem oldGate : ¬ Required FixedPrefix.Example.gate :=
  fun h => FixedPrefix.Example.outside.2.2 (previous h ReplyFinite.sample)

theorem bottomControl (t j v b) :
    ¬ holds (policy v) N initial seed ((emptyTrial t j).probe b) :=
  outside _ _ _

/-- Silence at legal tags does not imply equality of graph values. -/
theorem leak : ∃ n, Closed n ∧ Silent n ∧ low N seed n ∧ ap n Fibre.hi ≠ bot := by
  let n := Tags.point (Tags.token 0)
  have h : Silent n := by
    intro i
    apply Tags.miss _ _ (codes.valid i)
    intro f
    have z := f .ground (by simp)
    cases i with
    | zero => exact z
    | succ i => exact Tags.noGround i z
  refine ⟨n,cp _,h,atCarrier h _,?_⟩
  have u : ap n Fibre.hi .ground :=
    ⟨[.ground],Ent.refl,by
      intro x hx
      simp at hx
      subst x
      exact Ent.refl⟩
  intro e
  rw [e] at u
  exact u

end F17.Layered.Paired
