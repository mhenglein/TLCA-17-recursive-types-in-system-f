import Nest
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- Carry just the actual remaining suffix. -/
def Room (t : Ty) (par : Option Site) (s : Word) :=
  ∀ w : Word, (match par with
    | none => Written t w
    | some x => ∀ h, Tall x h → Written x.ty (w ++ [h])) →
    ∃ v, Written t v ∧ w ++ s ≤ v

theorem Room.push {t par s x n z} (room : Room t par s) (sub : Within x.ty t)
    (place : Located t par x (n < z)) (len : Tall x z) (le : n ≤ z) :
    Room t (some x) (n::s) := by
  intro w accept
  have written := accept z len
  rcases Nat.eq_or_lt_of_le le with rfl|lt
  · rw [← List.singleton_append,← List.append_assoc]
    apply room
    cases par with
    | none => exact .inside sub written
    | some y =>
      rcases place with ⟨u,own,under⟩|⟨_,bad⟩
      · exact fun _ h => .join h own (.inside under written)
      exact False.elim (Nat.lt_irrefl _ bad)
  · refine ⟨_,.inside sub written,?_⟩
    clear written accept
    induction w with
    | nil => exact List.le_of_lt (.rel lt)
    | cons _ _ ih =>
      intro bad
      cases bad with
      | rel e => exact Nat.lt_irrefl _ e
      | cons e => exact ih e

theorem transferWord {t d w} (word : Written d w) {par} {b : Visit t d}
    (ready : Ready par b) {s} (room : Room t par s) :
    ∃ v, Written t v ∧ w ++ s ≤ v := by
  induction word generalizing par s with
  | empty =>
    apply room
    cases par with
    | none => exact .empty
    | some _ => exact fun _ h => .single h
  | inside sub _ ih =>
    obtain ⟨_,live⟩ := belowReady sub ready
    exact ih live room
  | single len =>
    obtain ⟨p⟩ := b.stop
    obtain ⟨_,_,sub,place,tall,le,_⟩ := chooseSite ready p len
    exact room.push sub place tall le [] (fun _ h => .single h)
  | join len own _ ih =>
    obtain ⟨p⟩ := b.stop
    obtain ⟨_,_,sub,place,tall,le,kids⟩ := chooseSite ready p len
    obtain ⟨_,live⟩ := kids _ own
    rw [List.append_assoc]
    exact ih live (room.push sub place tall le)

open F17.CarrierAmplification F17.CarrierAmplification.Continuation F17.Stream

theorem transferAll {u v : Ty} {e d : Tm}
    (tree : Both v [] u base base 0 1 0 1 [] (start u v e d)) {w} (word : Written u w) :
    ∃ a, Written v a ∧ w ≤ a := by
  let b : Visit v u := ⟨_,_,_,_,_,_,_,_,_,_,tree,baseSlots,_,emptyMap v⟩
  have startRoom : Room v none [] := fun w h => ⟨w,h,by simp⟩
  simpa using transferWord (b:=b) word
    ⟨⟨1,Nat.le_refl _,List.mem_cons_self⟩,fun _ eq => by cases eq⟩ startRoom

#print axioms transferAll
end Cut17.Numbered.Shadow
