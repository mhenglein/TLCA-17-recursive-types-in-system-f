import FrontierResearch.TraceSubsets.Sequence

/-! The handler consisting of every gate passes at the
restricted menu because one reply must be missing. -/
namespace F17.TraceSubsets
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
variable {q r : SeqD} {i n : Nat} {m : Test → Prop} {e d : Tm} {f : Node → Node}

noncomputable def gatesAt (f : Node → Node) (q : SeqD) := family (gate f q)

noncomputable def entries (f : Node → Node) (q : SeqD) (S : Nat → Prop) : SetD :=
  fun z => ∃ i, S i ∧ z = source f q i

theorem gateOut {L j u p z} :
    out (gatesAt f q) L j u p z ↔ L 1 ∧
      ∃ i, z = leaf i ∧ (j (point i) ∧ j (extraPoint f q i)) ∧ fits u (before q i) ∧ fits p (requests q i) := by
  constructor
  · rintro ⟨b,⟨c,⟨d,⟨k,⟨i,h⟩,e⟩,l⟩,r⟩,s⟩
    obtain ⟨rfl,h1⟩ := codeEq forest.ty h
    obtain ⟨rfl,h2⟩ := codeEq forest.tm h1
    obtain ⟨rfl,h3⟩ := codeEq forest.tm h2
    obtain ⟨rfl,h4⟩ := codeEq forest.tm h3
    exact ⟨(fitsOne _ _).mp e,i,h4,(by simpa [fitsAt] using l),r,s⟩
  rintro ⟨e,i,rfl,l,r,s⟩
  exact ⟨_,⟨_,⟨_,⟨single 1,⟨i,rfl⟩,(fitsOne _ _).mpr e⟩,
    (by simpa [fitsAt] using l)⟩,r⟩,s⟩

theorem entryOut {L g z S} :
    call (atType (entries f q S) L) g z ↔
      ∃ i, S i ∧ z = leaf i ∧ ∀ j, j ≤ i → g (gate f q j) := by
  constructor
  · rintro ⟨k,⟨l,⟨i,s,h⟩,_⟩,b⟩
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty h).2
    exact ⟨i,s,u,fun j e => sees.mp b j (Nat.lt_succ_of_le e)⟩
  rintro ⟨i,h,rfl,b⟩
  exact ⟨_,⟨0,⟨i,h,rfl⟩,fitsEmpty _⟩,sees.mpr (fun j e => b j (Nat.le_of_lt_succ e))⟩

theorem gatesLegal (b : Function.Injective f) (q t) :
    (handler (narrow q) (J (narrow q) t) answer).holds (gatesAt f q) := by
  intro L X c j hj u hu p hp all
  have g (i) : (j (point i) ∧ j (extraPoint f q i)) ∧ fits u (before q i) ∧ fits p (requests q i) := by
    obtain ⟨k,v,r⟩ := (gateOut.mp (all i)).2
    cases v;exact r
  rcases (special c (gateOut.mp (all 0)).1).2 with a|⟨z,w,e⟩|⟨k,lost⟩
  · apply hu _ a
    intro i
    exact ⟨first q (i+1),(fitsOne _ _).mp (g (i+1)).2.1,sees.mpr fun r _ => ⟨r,rfl⟩⟩
  · by_cases a : ∃ i, z = guarded i
    · obtain ⟨i,rfl⟩ := a
      exact forbidden _ t (hj _ e) i ⟨single (guarded i),(g i).1.1,(fitsOne _ _).mpr rfl⟩
    obtain ⟨i,d⟩ := eventually b (fun j h => a ⟨j,h⟩) w
    exact forbidden _ t (hj _ e) i ⟨single (watch f q i),(g i).1.2,(fitsOne _ _).mpr d⟩
  apply lost
  apply X.smaller _ (hp _ _ (atAny _ k least) _ least.empty)
  rintro z ⟨i,d,rfl⟩
  have l := requested.mp (g (k+i+1)).2.2 k (by omega) i (by omega) d
  exact ⟨0,⟨single (k+2),l,(fitsOne _ _).mpr rfl⟩,fitsEmpty _⟩

theorem losesAll (b : Function.Injective f) (q t) :
    ¬ (layer (narrow q) (J (narrow q) t)).holds (entries f q (fun _ => True)) := by
  intro h
  apply h _ _ ((narrow q).all answer) _ (gatesLegal b q t)
  exact fun i => entryOut.mpr ⟨i,trivial,rfl,fun j _ => ⟨j,rfl⟩⟩

end F17.TraceSubsets
