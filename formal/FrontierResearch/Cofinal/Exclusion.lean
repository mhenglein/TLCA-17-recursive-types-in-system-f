import FrontierResearch.Cofinal.Context

namespace F17.Cofinal
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin finAp closedVal closedAbs
  Can Assignment extendAt allTags point)
open Tags.Boundary (finId)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Layered (add name seed large low ΓD Good)
open Height (field node see sub)
open ReplyRange (const cc kc finConst)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-! Replies may also use h to precompute any values at types
which transfer. The remaining computation can use the full syntax. -/
open Tags (val)
open Layered.Request

def Transfers (t : Ty) := ∀ {j π x}, low t π x → holds j t π x

/-- This certificate is sufficient, with no completeness assumption.
The application rule admits any finite list of earlier computations. -/
inductive Via : Tm → Ty → Prop
  | independent {m t} : Has 4 ΓD m t → avoid 9 m = true → Via m t
  | earlier {m t} : Has 4 ΓD m t → Transfers t → Via m t
  | app {m u s t} : Via m (.arr s t) → Via u s → Via (.app m u) t
  | conv {m u t} : Conv m u → Via u t → Via m t

theorem Via.pass {m t} (p : Via m t) {π ζ s j}
    (v : Good π ΓD ζ s) (f : Fresh ζ j) : holds j t π (val m ζ s) := by
  induction p with
  | independent h a => exact without v f h a
  | earlier h tr => exact tr (v.get _ _ _ h)
  | app _ _ l r => exact l _ (closedVal _ v.g v.r) r
  | conv e _ h => rw [Tags.sound e v.g v.r]; exact h

theorem separate {m t π ζ s} (via : Via m (H a))
    (v : Good (add (name (large t)) π) ΓD ζ s) :
    val m ζ s ≠ ReplyFinite.handler := by
  intro e
  obtain ⟨j,f⟩ := chooseFresh v.l
  have p := via.pass v f
  rw [e] at p
  exact fails _ _ _ p

theorem excludes {m r} (h : Has 4 ΓD m (H a)) (p : Via m (H a))
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (ctor m) r := by
  intro law
  obtain ⟨d,k⟩ := ReplyArguments.necessary (f := P a) h hr law ReplyFinite.sample
  obtain ⟨B,Z,ζ,s,v,_,e⟩ := k d (Layered.notLarge d)
  exact separate p v e

theorem avoids {m u r} (h : Has 4 ΓD m (H a)) (e : Conv m u)
    (hu : Has 4 ΓD u (H a)) (p : avoid 9 u = true)
    (hr : Has 0 [] r (RType N)) : ¬ Algebra.Law N (ctor m) r :=
  excludes h (.conv e (.independent hu p)) hr

/-- Any copy requires the same earlier h to fail at every fresh tag. -/
def witness (m : Tm) (d t : Ty) :=
  ∃ B Z ζ s,
    let π := add (name (large t)) (add (name Z) (add (name B) (add (name d) seed)))
    Good π ΓD ζ s ∧ ζ 0 = codes.get 1 ∧ val m ζ s = ReplyFinite.handler ∧
      ∀ j, Fresh ζ j → ¬ holds j (H (.var 3)) π (s 9)

theorem necessary {m r} (h : Has 4 ΓD m (H a)) (hr : Has 0 [] r (RType N))
    (law : Algebra.Law N (ctor m) r) :
    ∃ d, ∀ t, d ≠ large t → witness m d t := by
  obtain ⟨d,k⟩ := ReplyArguments.necessary (f := P a) h hr law ReplyFinite.sample
  refine ⟨d,fun t e => ?_⟩
  obtain ⟨B,Z,ζ,s,v,tag,eq⟩ := k t e
  exact ⟨B,Z,ζ,s,v,tag,eq,fun _ f => lost v f h eq⟩

theorem limitation : witness ReplyRange.reply a a ∧ ¬ Via ReplyRange.reply (H a) := by
  have v := ReplyFinite.Pointwise.good
  have e := ReplyFinite.Pointwise.equal
  exact ⟨⟨a,a,_,_,v,rfl,e,fun _ f => lost v f ReplyRange.replyTyped e⟩,
    fun p => separate p v e⟩

theorem previous {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N ReplyArguments.make r :=
  excludes ReplyArguments.typed (.independent ReplyArguments.typed rfl) hr

end F17.Cofinal
