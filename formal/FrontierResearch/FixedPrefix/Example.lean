import FrontierResearch.FixedPrefix.Masked

namespace F17.FixedPrefix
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

open Layered.Request
open Tags (val)

namespace Example
open Tm
open ReplyRange (tags assignment arg)
open ReplyFinite.Pointwise (env good equal)
open Cofinal.Example (value run vf vc vp)

/-- Replace p in the old example by the reader constantly returning n. -/
def reset := put 10 (gen (lam a (var 5))) (ReplyRange.reply.liftAt 11)
def gate := app (inst (app (inst (var 10) (.var 1)) (var 3)) (H a))
  (lam (Q (H a)) (reset.liftAt 0))
def recover := app decode (app (ctor gate) (var 0))
def iterate := app foldI (app (ctor gate) (var 0))

theorem typed : Has 4 ΓD gate (H a) := FiniteSpecialisation.Check.sound rfl
theorem controls :
    Has 0 [] (ctor gate) (.arr (P N) N) ∧
    Has 0 [P N] recover (P N) ∧ Has 1 [P N,FiniteSpecialisation.Joint.K a] iterate a ∧
    Conv recover (var 0) ∧ Conv iterate rhs := by
  refine ⟨FiniteSpecialisation.Check.sound rfl,FiniteSpecialisation.Check.sound rfl,
    FiniteSpecialisation.Check.sound rfl,?_,?_⟩
  · apply Conv.trans _ ((expandN (var 0)).property)
    exact (FiniteSpecialisation.Check.norm 40 recover).property
  apply Conv.trans (FiniteSpecialisation.Check.norm 40 iterate).property
  exact (FiniteSpecialisation.Check.norm 40 rhs).property.symm

theorem exclude {r} (hr : Has 0 [] r (RType N)) :
    ¬ Algebra.Law N (ctor gate) r := excludes typed .refl typed rfl hr

def input := const (const value)
def changed : Env := fun i => if i = 10 then input else env i

theorem valid : Good assignment ΓD tags changed := by
  refine ⟨good.g,?_,good.l,?_⟩
  · intro i
    unfold changed
    split
    · exact cc (cc vc)
    · exact good.r i
  intro i t e
  unfold changed
  split
  · rename_i eq
    subst i
    cases e
    intro j _ X x cx _
    rw [input,kc (codes.valid _),kc cx]
    exact vp _
  exact good.p i t e

theorem restored : val reset tags changed = ReplyFinite.handler := by
  have id : insert 10 bot changed = insert 11 input env := by
    funext i
    by_cases h : i < 10
    · simp [Pure.Model.insert,changed,h,show i < 11 by omega,show i ≠ 10 by omega]
    by_cases k : i = 10
    · subst i; rfl
    by_cases l : i = 11
    · subst i; rfl
    simp [Pure.Model.insert,changed,h,k,l,show ¬ i < 11 by omega,show i-1 ≠ 10 by omega]
  rw [reset,Tags.subTm]
  change val _ _ (insert 10 bot changed) = _
  rw [id,Tags.upTm,equal]

theorem copies : val gate tags changed = ReplyFinite.handler := by
  rw [gate,val,val,val,val,val]
  change ap (ap (ap (ap input (codes.get 0)) bot) bot) _ = _
  rw [input,kc (codes.valid _),kc cb,value,kc cb,run,
    eval vf (closedVal _ valid.g valid.r),arg _ _ _ _ cb,← insert_zero,Tags.upTm,restored]

theorem outside : ReplyArguments.Copies gate ReplyFinite.sample a a ∧
    ¬ Cofinal.Via gate (H a) ∧ ¬ Required gate ReplyFinite.sample :=
  ⟨⟨a,a,_,_,valid,rfl,copies⟩,fun p => Cofinal.separate p valid copies,
    misses .refl typed rfl⟩
end Example

end F17.FixedPrefix
