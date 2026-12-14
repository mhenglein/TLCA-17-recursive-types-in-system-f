import FrontierResearch.MenuDiagonal.Code
import FrontierResearch.PositiveRequests.Choice

/-! Raw universal and conjunction tests, and a single raw fixed
point, all independent of the interpretation of the carrier. -/
namespace F17.MenuDiagonal
open Pure.Model Diagonal CarrierAmplification FiniteSpecialisation.Relative
open Tags (ap absD bot cb cp closedAbs closedAp constFin finAp eval)
open Tags.Boundary (finId)
open PositiveRequests (dispatch atCode)
open Joins (identity ci)

def atTag (b : Ty) (f : D) := dispatch fun i => if i = b then f else bot
def forallAt (e b f) := E e vv identity (atTag b f)

theorem tagGood (b) {f} (g : Closed f) : Closed (atTag b f) := by
  apply PositiveRequests.closed
  intro i; split
  · exact g
  exact cb

theorem tagged (b) {f} (h : Tags.Fin f) : Tags.Fin (fun z => atTag b (f z)) := by
  rintro z a ⟨i,g,k⟩
  by_cases t : i = b
  · rw [if_pos t] at k
    obtain ⟨l,u,v⟩ := h z _ k
    exact ⟨l,u,fun y b' => ⟨i,g,by simp only [if_pos t]; exact v y b'⟩⟩
  rw [if_neg t] at k
  exact False.elim k

theorem allFin (e b) {f} (h : Tags.Fin f) : Tags.Fin (fun z => forallAt e b (f z)) :=
  finite _ _ (constFin _) (tagged _ h)

def two (c : Ty) (x y : D) := dispatch fun i =>
  if i = vv then absD (fun _ => x) else if i = c then absD (fun _ => y) else bot
def conj (e c x y) := E e vv identity (two c x y)

theorem twoGood (c) {x y} (u : Closed x) (v : Closed y) : Closed (two c x y) := by
  apply PositiveRequests.closed
  intro i; split
  · exact closedAbs (constFin _) fun _ _ => u
  split
  · exact closedAbs (constFin _) fun _ _ => v
  exact cb

theorem twoFin (c) {x y} (u : Tags.Fin x) (v : Tags.Fin y) :
    Tags.Fin (fun z => two c (x z) (y z)) := by
  rintro z a ⟨i,g,k⟩
  by_cases t : i = vv
  · rw [if_pos t] at k
    obtain ⟨l,r,f⟩ := u z _ k
    exact ⟨l,r,fun w b => ⟨i,g,by simp only [if_pos t]; exact f w b⟩⟩
  rw [if_neg t] at k
  by_cases s : i = c
  · rw [if_pos s] at k
    obtain ⟨l,r,f⟩ := v z _ k
    exact ⟨l,r,fun w b => ⟨i,g,by simp only [if_neg t,if_pos s]; exact f w b⟩⟩
  rw [if_neg s] at k
  exact False.elim k

theorem conjFin (e c) {x y} (u : Tags.Fin x) (v : Tags.Fin y) :
    Tags.Fin (fun z => conj e c (x z) (y z)) :=
  finite _ _ (constFin _) (twoFin _ u v)

variable {W : Policy} {n b c : Ty} {e d : Tm} {f x y : D}
  (h : Embeds 0 (T n) n e d) (a : menu W e d)
include h a

theorem universal (o : b.ok 0) (g : Closed f) :
    J W n (forallAt e b f) ↔ ∀ z, Closed z → covers W b z → J W n (ap f z) := by
  rw [forallAt,onReader h a (tagGood _ g)]
  simp only [atTag,atCode]
  constructor
  · intro t z u p
    simpa using t b o z u p
  intro t i _ z u p
  split
  next r => subst i; exact t _ u p
  rw [Tags.apBot]; exact basic _ _ _

theorem conjunction (o : c.ok 0) (k : separates W c) (u : Closed x) (v : Closed y) :
    J W n (conj e c x y) ↔ J W n x ∧ J W n y := by
  have b : c ≠ vv := by
    rintro rfl
    let top : Tags.Can := ⟨fun _ => True,trivial⟩
    have t := (k top).mp (free a _)
    have r : top.holds (pair bot bot) := trivial
    rw [t] at r
    exact r bot rfl
  rw [conj,onReader h a (twoGood _ u v)]
  simp only [two,atCode]
  constructor
  · intro t
    have p := t vv validVV bot cb ⟨Tags.tiny,free a _,rfl⟩
    have q := t c o bot cb ⟨unequal,(k _).mpr rfl,unequal.base⟩
    rw [if_pos rfl,eval (constFin _) cb] at p
    rw [if_neg b,if_pos rfl,eval (constFin _) cb] at q
    exact ⟨p,q⟩
  rintro ⟨p,q⟩ i _ z g _
  split
  · rw [eval (constFin _) g]; exact p
  split
  · rw [eval (constFin _) g]; exact q
  rw [Tags.apBot]; exact basic _ _ _

end F17.MenuDiagonal
