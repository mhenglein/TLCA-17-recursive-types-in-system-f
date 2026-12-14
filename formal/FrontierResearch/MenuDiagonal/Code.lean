import FrontierResearch.CarrierAmplification.Deletion
import FrontierResearch.Height.Chain

/-! Encode truth tests by the actual encoder at a split.
The inequality predicate is external to the graphs. -/
namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (Can ap absD initial bot cb cp closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open Joins (identity ci)

def J (W : Policy) (n : Ty) := holds W n initial
def E (e b j p) := ap (raw I e) (request b j p)
theorem ec (e b j p) : Closed (E e b j p) := closedAp (closedRaw _ _) _
theorem finite (e b) {j p} (u : Tags.Fin j) (v : Tags.Fin p) :
    Tags.Fin (fun x => E e b (j x) (p x)) := by
  apply finAp (constFin _)
  intro x t
  exact finAp (finAp (finAp (constFin _) u) (constFin _)) v x (cod (cod t))

def pair (x y : D) := ExactStep.record (code vv) x y bot
def unequal : Can :=
  ⟨fun x => ∀ y, x ≠ pair y y,fun _ => (ExactStep.present _ _ _ _).symm⟩
def separates (W : Policy) (c : Ty) := ∀ q, W c q ↔ q = unequal

theorem pairClosed {x y} (u : Closed x) (v : Closed y) : Closed (pair x y) :=
  Halving.packClosed (Halving.packClosed (cp _) u) (Halving.packClosed v cb)
theorem checked (x y) : unequal.holds (pair x y) ↔ x ≠ y := by
  constructor
  · intro h e; subst y; exact h x rfl
  intro h z e
  have k := ExactStep.fields e
  exact h (k.2.1.trans k.2.2.1.symm)

def ne (e c x y) := E e c bot (copy (pair x y))
theorem neClosed (e c x y) : Closed (ne e c x y) := ec _ _ _ _
theorem neFin (e c) {x y} (u : Tags.Fin x) (v : Tags.Fin y) :
    Tags.Fin (fun z => ne e c (x z) (y z)) := by
  apply finite _ _ (constFin _)
  exact fun z t => ExactStep.finite (constFin _) u v (constFin _) z (cod (cod t))

variable {W : Policy} {n b c : Ty} {e d : Tm} {p j x y : D}
  (h : Embeds 0 (T n) n e d) (a : menu W e d)
include h a

theorem exactAt (o : b.ok 0) (u : Closed j) (v : Closed p) :
    J W n (E e b j p) ↔ fits W n b j p :=
  (reflect h a (closedRequest _ _ _)).trans (access o a u v)

theorem selects (o : b.ok 0) (u : Closed x) :
    J W n (E e b bot (copy x)) ↔ covers W b x := by
  rw [exactAt h a o cb (copyClosed u)]
  constructor
  · rintro ⟨q,m,_,t⟩
    have v := t vv validVV Tags.tiny (free a _) bot cb rfl
    rw [copyAt _ _ cb] at v
    exact ⟨q,m,v⟩
  rintro ⟨q,m,v⟩
  refine ⟨q,m,fun _ _ _ => ?_,?_⟩
  · rw [Tags.apBot]; exact basic _ _ _
  intro i _ _ _ z g _
  rw [copyAt _ _ g]; exact v

theorem inequality (o : c.ok 0) (k : separates W c) (u : Closed x) (v : Closed y) :
    J W n (ne e c x y) ↔ x ≠ y := by
  rw [ne,selects h a o (pairClosed u v),← checked]
  exact ⟨fun ⟨_,m,l⟩ => ((k _).mp m) ▸ l,fun l => ⟨_,(k _).mpr rfl,l⟩⟩

theorem onReader (v : Closed p) :
    J W n (E e vv identity p) ↔
      ∀ i : Ty, i.ok 0 → ∀ z, Closed z → covers W i z → J W n (ap (ap p (code i)) z) := by
  rw [exactAt h a validVV ci v]
  constructor
  · rintro ⟨q,_,j,u⟩ i o z g ⟨b,k,w⟩
    have r := j _ (closedAp (closedAp v _) _) (u i o b k _ g w)
    rwa [identity,eval finId (closedAp (closedAp v _) _)] at r
  intro t
  refine ⟨interp W n initial,free a _,?_,fun i o b k z g w => t i o z g ⟨b,k,w⟩⟩
  intro z g u
  rw [identity,eval finId g]
  exact u

end F17.MenuDiagonal
