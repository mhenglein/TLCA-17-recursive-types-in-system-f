# cert/Descent.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Paint
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 2000000

/-- A strict gain at an earlier letter beats every remaining suffix. -/
def Ahead (w v : Word) := ∀ tail : Word, w ++ tail ≤ v

theorem Ahead.le {w v} (h : Ahead w v) : w ≤ v := by
  simpa using h []

theorem Ahead.more {w v} (h : Ahead w v) (i : Nat) : Ahead (w ++ [i]) v := by
  intro tail
  rw [List.append_assoc]
  exact h _

theorem gain (w : Word) {i j} (lt : i < j) : Ahead (w ++ [i]) (w ++ [j]) := by
  intro tail
  rw [List.append_assoc]
  induction w with
  | nil => exact List.le_of_lt (.rel lt)
  | cons x w ih =>
    intro bad
    cases bad with
    | rel e => exact Nat.lt_irrefl _ e
    | cons e => exact ih e

/-- Under a parent the transferred word can either be followed
    exactly by any witnessed parent length, or it already wins
    against any remaining suffix, including the parent letter. -/
def Reply (t : Ty) (parent : Option Site) (w : Word) : Prop :=
  match parent with
  | none => ∃ v, Written t v ∧ w ≤ v
  | some x => (∀ k, Tall x k → Written x.ty (w ++ [k])) ∨
      ∃ v, Written x.ty v ∧ Ahead w v

theorem nilReply (t par) : Reply t par [] := by
  cases par with
  | none => exact ⟨[],.empty,List.le_refl _⟩
  | some x => exact Or.inl (fun k h => .single h)

theorem Inside.append {x d w} (place : Inside x d) (word : Written d w) :
    ∀ k, Tall x k → Written x.ty (w ++ [k]) := by
  obtain ⟨_,own,sub⟩ := place
  exact fun _ len => .join len own (.inside sub word)

theorem Inside.includeWord {x d w} (place : Inside x d) (word : Written d w) :
    Written x.ty w := by
  obtain ⟨_,own,sub⟩ := place
  suffices e : ∀ {y u}, Owns y u → Within u y.ty from .inside (sub.trans (e own)) word
  intro y u h
  induction h with
  | child dom _ => exact .step dom .self
  | same hor _ ih => cases hor; exact ih

/-- Reuse is allowed only in the strict case. The first strict
    improvement makes all outer lengths irrelevant. -/
theorem relay {t par x early w n z}
    (whereAt : Located t par x early) (tall : Tall x z)
    (le : n ≤ z) (strict : early → n < z)
    (reply : Reply t (some x) w) : Reply t par (w ++ [n]) := by
  have compare : (¬ early ∧ Written x.ty (w ++ [n])) ∨
      ∃ v, Written x.ty v ∧ Ahead (w ++ [n]) v := by
    rcases reply with add|⟨v,word,win⟩
    · rcases Nat.eq_or_lt_of_le le with eq|lt
      · subst z
        exact Or.inl ⟨fun h => Nat.lt_irrefl _ (strict h),add _ tall⟩
      · exact Or.inr ⟨_,add _ tall,gain w lt⟩
    · exact Or.inr ⟨_,word,win.more _⟩
  cases par with
  | none =>
    rcases compare with ⟨_,word⟩|⟨v,word,win⟩
    · exact ⟨_,.inside whereAt word,List.le_refl _⟩
    · exact ⟨_,.inside whereAt word,win.le⟩
  | some y =>
    rcases whereAt with inside|⟨rfl,old⟩
    · rcases compare with ⟨_,word⟩|⟨v,word,win⟩
      · exact Or.inl (inside.append word)
      · exact Or.inr ⟨_,inside.includeWord word,win⟩
    · exact Or.inr (compare.resolve_left (fun h => h.1 old))

theorem transferWord {t d w} (word : Written d w) {par} {b : Visit t d}
    (ready : Ready par b) : Reply t par w := by
  induction word generalizing par with
  | empty => exact nilReply _ _
  | inside sub _ ih =>
    obtain ⟨_,live⟩ := belowReady sub ready
    exact ih live
  | single len =>
    obtain ⟨p⟩ := b.stop
    obtain ⟨f,r,lay,first,_,odd,place⟩ := selectRoot ready p len.bind
    obtain ⟨_,tall,le,strict⟩ := fullLength len p lay first odd
    exact relay place tall le strict (nilReply _ _)
  | join len own _ ih =>
    obtain ⟨p⟩ := b.stop
    obtain ⟨f,r,lay,first,lt,odd,place⟩ := selectRoot ready p len.bind
    obtain ⟨_,tall,le,strict⟩ := fullLength len p lay first odd
    obtain ⟨c,base,live⟩ := startActive own ready.1 p lay first lt odd
    apply relay place tall le strict
    exact ih (b:=c) ⟨base,fun _ eq => by cases eq; exact live⟩

open F17.CarrierAmplification F17.CarrierAmplification.Continuation F17.Stream

/-- This uses witnessed paths throughout and does not need a
    correctness theorem for the alternative finite path calculator. -/
theorem transferAll {u v : Ty} {e d : Tm}
    (tree : Both v [] u base base 0 1 0 1 [] (start u v e d)) {w} (word : Written u w) :
    ∃ a, Written v a ∧ w ≤ a := by
  let b : Visit v u := ⟨_,_,_,_,_,_,_,_,_,_,tree,baseSlots,_,emptyMap v⟩
  exact transferWord (t:=v) word (par:=none) (b:=b)
    ⟨⟨1,Nat.le_refl _,List.mem_cons_self⟩,fun _ eq => by cases eq⟩

theorem routeGoal : RouteGoal := by
  intro s e d _ tree w _ _ word
  exact transferAll tree word

theorem noRetraction {s : Ty} {e d : Tm} (o : s.ok 0)
    (he : Has 0 [] e (.arr (Z s) s)) (hd : Has 0 [] d (.arr s (Z s))) :
    ¬ Conv (.app d (.app e (.var 0))) (.var 0) := by
  intro raw
  obtain ⟨w,mem,top⟩ := maximum s
  obtain ⟨a,ok,le⟩ := transferAll (fromEquation o he hd raw) (grow o mem)
  exact (List.le_trans le (top a ok)) (longer w 1)

theorem noLaw {s : Ty} {c r : Tm}
    (o : s.ok 0) (hc : Has 0 [] c (.arr (Z s) s))
    (hr : Has 0 [] r (Interaction.recursion s (Z FiniteSpecialisation.Relative.a))) :
    ¬ Algebra.Law s c r :=
  conclude routeGoal o hc hr

#print axioms transferWord
#print axioms routeGoal
#print axioms noRetraction
#print axioms noLaw
end Cut17.Numbered.Shadow

````
