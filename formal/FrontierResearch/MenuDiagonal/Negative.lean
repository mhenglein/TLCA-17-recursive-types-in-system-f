import FrontierResearch.MenuDiagonal.Range

/-! Both projections of a menu have their complements coded at J. -/
namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (ap absD bot cb closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open PositiveRequests (atCode)

def common (W : Policy) (b : Ty) (x : D) := ∀ q, W b q → q.holds x
def noUnion (e b c x) := E e c bot (atTag b (absD (pair x)))
def noMeet (e b c x) := E e b (absD (ne e c x)) bot

theorem pairFin {x y} (u : Tags.Fin x) (v : Tags.Fin y) :
    Tags.Fin (fun z => pair (x z) (y z)) := ExactStep.finite (constFin _) u v (constFin _)

theorem noUnionFin (e b c) {x} (u : Tags.Fin x) : Tags.Fin (fun z => noUnion e b c (x z)) :=
  finite _ _ (constFin _) (tagged _ fun z a =>
    pairFin u (constFin (hull (dom a))) z (cod a))

theorem noMeetFin (e b c) {x} (u : Tags.Fin x) : Tags.Fin (fun z => noMeet e b c (x z)) :=
  finite _ _ (fun z a => neFin _ _ u (constFin (hull (dom a))) z (cod a)) (constFin _)

variable {W : Policy} {n b c : Ty} {e d : Tm} {f x : D}
  (h : Embeds 0 (T n) n e d) (m : menu W e d) (o : c.ok 0) (k : separates W c)
  (l : b.ok 0)
include h m o k l

theorem unionTest (u : Closed x) :
    J W n (noUnion e b c x) ↔ ¬ covers W b x := by
  have t : Tags.Fin (pair x) := pairFin (constFin _) finId
  rw [noUnion,exactAt h m o cb (tagGood _ (closedAbs t fun _ v => pairClosed u v))]
  constructor
  · rintro ⟨q,a,_,v⟩ ⟨z,g,y⟩
    have test := v b l z g x u y
    rw [(k _).mp a,atTag,atCode,if_pos rfl,eval t u] at test
    exact (checked _ _).mp test rfl
  intro s
  refine ⟨unequal,(k _).mpr rfl,fun _ _ _ => ?_,?_⟩
  · rw [Tags.apBot]; exact basic _ _ _
  intro i _ q a y v g
  rw [atTag,atCode]
  split
  · subst i
    rw [eval t v,checked]
    intro eq; subst y; exact s ⟨_,a,g⟩
  rw [Tags.apBot]
  exact unequal.base

theorem meetTest (u : Closed x) :
    J W n (noMeet e b c x) ↔ ¬ common W b x := by
  have t : Tags.Fin (ne e c x) := neFin _ _ (constFin _) finId
  rw [noMeet,exactAt h m l (closedAbs t fun _ _ => neClosed _ _ _ _) cb]
  constructor
  · rintro ⟨q,a,v,_⟩ r
    have test := v x u (r q a)
    change J W n _ at test
    rw [eval t u,inequality h m o k u u] at test
    exact test rfl
  intro s
  unfold common at s
  obtain ⟨q,g⟩ := Classical.not_forall.mp s
  refine ⟨q,Classical.byContradiction (fun a => g (fun z => False.elim (a z))),?_,?_⟩
  · intro y v z
    change J W n _
    rw [eval t v,inequality h m o k u v]
    rintro rfl
    exact g (fun _ => z)
  intro _ _ _ _ _ _ _
  rw [Tags.apBot,Tags.apBot]
  exact q.base

theorem strict (v : Closed f) :
    (∃ x, Closed x ∧ (J W n x ↔ ¬ covers W b (ap f x))) ∧
    (∃ x, Closed x ∧ (J W n x ↔ ¬ common W b (ap f x))) := by
  have t := finAp (constFin f) (finAp finId finId)
  constructor
  · obtain ⟨u,s⟩ := raw (F := fun x => noUnion e b c (ap f x))
      (noUnionFin e b c t) (fun _ => ec _ _ _ _)
    exact ⟨_,u,(iff_of_eq (congrArg (J W n) s)).trans (unionTest h m o k l (closedAp v _))⟩
  obtain ⟨u,s⟩ := raw (F := fun x => noMeet e b c (ap f x))
    (noMeetFin e b c t) (fun _ => ec _ _ _ _)
  exact ⟨_,u,(iff_of_eq (congrArg (J W n) s)).trans (meetTest h m o k l (closedAp v _))⟩

end F17.MenuDiagonal
