import FrontierResearch.Positions.Reflect
import FrontierResearch.Fibre.Window

/-! A mask for all orders of the private tags. One detector per tag
checks whether it was supplied anywhere along the result spine. -/
namespace F17.Markers
open Pure.Model
open Tags (ap apBot bot cb codes count absD constFin closedAbs closedAp eval)
open Positions (call callClosed big bigAp bigClosed)
open Square (joinD cj combine)
open Fibre (guard guardClosed onTag offTag)

def cap (x y : D) : D := fun a => x a ∧ y a

theorem closedCap {x y} (cx : Closed x) (cy : Closed y) : Closed (cap x y) :=
  fun _ _ e z => ⟨cx e z.1,cy e z.2⟩

theorem capAp {x y} (cx : Closed x) (cy : Closed y) (u) :
    ap (cap x y) u = cap (ap x u) (ap y u) := by
  funext a
  apply propext
  constructor
  · rintro ⟨us,⟨p,q⟩,r⟩
    exact ⟨⟨us,p,r⟩,⟨us,q,r⟩⟩
  · rintro ⟨⟨us,p,r⟩,⟨vs,q,s⟩⟩
    refine ⟨us ++ vs,⟨cx ?_ p,cy ?_ q⟩,?_⟩
    · exact Ent.arrow (fun t ht => ⟨t,List.mem_append_left _ ht,.refl⟩) .refl
    · exact Ent.arrow (fun t ht => ⟨t,List.mem_append_right _ ht,.refl⟩) .refl
    · intro t ht
      exact (List.mem_append.mp ht).elim (r t) (s t)

theorem capCall {x y} (cx : Closed x) (cy : Closed y) (us) :
    call (cap x y) us = cap (call x us) (call y us) := by
  induction us generalizing x y with
  | nil => rfl
  | cons u us ih => simp only [call,capAp cx cy,ih (closedAp cx _) (closedAp cy _)]

@[simp] theorem capBig (x) : cap x big = x :=
  funext fun _ => propext (and_iff_left trivial)

@[simp] theorem capEmpty (x) : cap x bot = bot :=
  funext fun _ => propext ⟨And.right,False.elim⟩

inductive Route : Ty → List Nat → List D → Prop where
  | stop (j) : Route (.var j) [] []
  | term {a b is us x} : Closed x → Route b is us → Route (.arr a b) is (x::us)
  | type {b is us} (i) : Route b is us → Route (.all b) (i::is) (codes.get i::us)

theorem Route.length {t is us} (p : Route t is us) : is.length = count t := by
  induction p <;> simp_all [count]

theorem callBig (us) : call big us = big := by
  induction us <;> simp_all [call,bigAp]

theorem callBot (us) : call bot us = bot := by
  induction us <;> simp_all [call]

def detector (j : Nat) : Ty → D
  | .var _ => bot
  | .arr _ b => absD (fun _ => detector j b)
  | .all b => joinD (guard j big) (absD (fun _ => detector j b))

theorem detectorClosed (j t) : Closed (detector j t) := by
  induction t with
  | var => exact cb
  | arr a b _ h => exact closedAbs (constFin _) (fun _ _ => h)
  | all b h => exact cj (guardClosed j bigClosed) (closedAbs (constFin _) (fun _ _ => h))

theorem detectKey {t is us} (p : Route t is us) (j) :
    call (detector j t) us = if j+1 ∈ is then big else bot := by
  induction p with
  | stop => simp [call,detector]
  | term c _ ih => rwa [call,detector,eval (constFin _) c]
  | type i _ ih =>
    rw [call,detector,combine,eval (constFin _) (codes.valid i)]
    by_cases e : i = j+1
    · subst i
      rw [onTag,show ∀ x, joinD big x = big from
        fun x => funext fun _ => propext ⟨fun _ => trivial,Or.inl⟩,callBig]
      simp
    · rw [offTag _ _ _ e,show ∀ x, joinD bot x = x from
        fun x => funext fun _ => propext ⟨fun a => a.elim False.elim id,Or.inr⟩,ih]
      simp [Ne.symm e]

def mask (t : Ty) : Nat → D
  | 0 => big
  | k+1 => cap (mask t k) (detector k t)

theorem maskClosed (t k) : Closed (mask t k) := by
  induction k with
  | zero => exact bigClosed
  | succ k h => exact closedCap h (detectorClosed _ _)

def Complete (k : Nat) (is : List Nat) := ∀ j, j < k → j+1 ∈ is

open Classical in
theorem maskCall {t is us} (p : Route t is us) (k) :
    call (mask t k) us = if Complete k is then big else bot := by
  induction k with
  | zero =>
    have e : Complete 0 is := fun _ h => False.elim (Nat.not_lt_zero _ h)
    simp [mask,callBig,e]
  | succ k h =>
    have e : Complete (k+1) is ↔ Complete k is ∧ k+1 ∈ is :=
      ⟨fun r => ⟨fun i hi => r i (by omega),r k (by omega)⟩, fun ⟨r,m⟩ i hi => by
        by_cases b : i = k
        · exact b.symm ▸ m
        · exact r i (by omega)⟩
    rw [mask,capCall (maskClosed _ _) (detectorClosed _ _),h,detectKey p]
    by_cases m : k+1 ∈ is <;> simp [m,e]

end F17.Markers
