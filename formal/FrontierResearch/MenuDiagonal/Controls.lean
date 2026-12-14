import FrontierResearch.MenuDiagonal.Field

namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval initial)
open Tags.Boundary (finId)
open PositiveRequests (atCode)

def meet (e b x) := ap (Diagonal.raw I e) (atTag b (absD fun _ => x))

theorem readsMeet {n e d W b x} (h : Embeds 0 (T n) n e d) (m : menu W e d)
    (l : Ty.ok 0 b) (u : Closed x) : J W n (meet e b x) ↔ common W b x := by
  rw [J,meet,reflect h m (tagGood _ (closedAbs (constFin _) fun _ _ => u))]
  constructor
  · intro t q z
    have p := t b l q z bot cb (basic _ _ _)
    rwa [atTag,atCode,if_pos rfl,eval (constFin _) cb] at p
  intro p i _ q z s v _
  rw [atTag,atCode]
  split
  next eq =>
    subst i
    rw [eval (constFin _) v]
    exact p q z
  rw [Tags.apBot]
  exact q.base

theorem bothSides {n e d W b c} (h : Embeds 0 (T n) n e d) (m : menu W e d)
    (o : Ty.ok 0 c) (k : separates W c) (l : Ty.ok 0 b)
    (a : W b (interp W n initial)) :
    (∃ x, Closed x ∧ covers W b x ∧ ¬ J W n x) ∧
    (∃ x, Closed x ∧ J W n x ∧ ¬ common W b x) := by
  obtain ⟨⟨x,u,r⟩,⟨y,v,s⟩⟩ := strict h m o k l Joins.ci
  rw [Joins.identity,eval finId u] at r
  rw [Joins.identity,eval finId v] at s
  have bad : ¬ J W n x := fun t => r.mp t ⟨_,a,t⟩
  have good : ¬ common W b y := fun t => s.mp (t _ a) t
  exact ⟨⟨_,u,Classical.byContradiction fun t => bad (r.mpr t),bad⟩,⟨_,v,s.mpr good,good⟩⟩

theorem available (e d : Tm) : ∃ b c, b ≠ c ∧ wide e d b ∧ wide e d c ∧
    ∀ L : Tags.Can → Prop, ∃ W, menu W e d ∧ separates W c ∧ W b = L := by
  obtain ⟨b,c,p,q,v⟩ := CarrierAmplification.two e d
  refine ⟨b,c,v,p,q,fun L => ⟨fun i w => (i = b → L w) ∧ (i = c → w = unequal),?_,?_,?_⟩⟩
  · intro i n w
    exact ⟨fun t => False.elim (n (t.symm ▸ p)),fun t => False.elim (n (t.symm ▸ q))⟩
  · intro a
    exact ⟨fun t => t.2 rfl,fun t => ⟨fun z => False.elim (v z.symm),fun _ => t⟩⟩
  funext w
  exact propext ⟨fun t => t.1 rfl,fun t => ⟨fun _ => t,fun z => False.elim (v z)⟩⟩

open FiniteSpecialisation in
theorem packages {b c : Ty} (o : c.ok 0) (l : b.ok 0) {f} (v : Closed f) :
    ∃ x, Closed x ∧ ∀ W, separates W c →
      (J W Joint.N x ↔ ¬ covers W b (ap f x)) ∧
      (J W Binary.N x ↔ ¬ covers W b (ap f x)) := by
  obtain ⟨u,r⟩ := raw (F := fun x => Field.trial b c (ap f x))
    (Field.trialFin b c (finAp (constFin f) (finAp finId finId)))
    (fun _ => Field.goodTrial _ _ _)
  exact ⟨_,u,fun _ k =>
    ⟨(iff_of_eq (congrArg (J _ Joint.N) r)).trans
       (Field.detects o k l (closedAp v _) (Joint.L FiniteSpecialisation.a)),
     (iff_of_eq (congrArg (J _ Binary.N) r)).trans
       (Field.detects o k l (closedAp v _) (Binary.L FiniteSpecialisation.a))⟩⟩

end F17.MenuDiagonal
