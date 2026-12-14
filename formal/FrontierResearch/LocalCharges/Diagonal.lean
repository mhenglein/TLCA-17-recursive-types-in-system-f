import FrontierResearch.LocalCharges.Pair

/-! There is no duplicate of the switched row in the
unchanged background. It supplies its own first-map request. -/
namespace F17.LocalCharges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (Place Input Bridge Change Visible Hidden count)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
variable {s t b : Ty} {e d : Tm} {p : Bool} {u v x y z : Node} {r : List Bool}
  {w : Bag Nat} {k : Bag Node}

open ChargedTests (Menu interp rigid test priced fixed freeRates market moves zeros)
open MarkerChanges (free)
variable {h : Node → Int} {σ : Env Node Int} {c : Int}

variable {a : Ty} {u' v' q : Node} {l : List Bool}
open FiniteSpecialisation.Relative (T)
open MarkerChanges (dummy Station)

open SuccessorStep (Policy SetD SetL Test Assign base J arr call atType layerJ handler payload sub codeEq)
open MarkerChanges (env plus root answer leafDistinct miss)
open ChildChoices (copy low up outside)
variable {m : Policy} {U : Test} {i j : Nat} {X Y : SetD} {f : Node → Node}


def label (v : Node) (i : Nat) (a : Node) : Bag Nat := if a = v then single i else 0
noncomputable def gates (t : Ty) (v : Node) (i : Nat) : SetD := fun z => ∃ q, z = gate t q (label v i q)
noncomputable def rows (t : Ty) (v : Node) : SetD := fun z => ∃ q, q ≠ v ∧ z = input t q 0
noncomputable def diagonal (t : Ty) (v : Node) (i : Nat) := plus (rows t v) (chosen t v i)

theorem entry : diagonal t v i z ↔ ∃ q, z = input t q (label v i q) := by
  constructor
  · rintro (⟨q,a,rfl⟩|rfl)
    · exact ⟨q,by rw [label,if_neg a]⟩
    exact ⟨v,by rw [label,if_pos rfl]⟩
  rintro ⟨q,rfl⟩
  by_cases h : q = v
  · subst q;right;rw [label,if_pos rfl]
  exact .inl ⟨q,h,by rw [label,if_neg h]⟩

theorem returns {L g} :
    call (atType (diagonal t v i) L) g z ↔
      ∃ a, z = answer a ∧ g (gate t a (label v i a)) := by
  constructor
  · rintro ⟨k,⟨l,h,_⟩,q⟩
    obtain ⟨a,e⟩ := entry.mp h
    obtain ⟨rfl,u⟩ := codeEq forest.tm (codeEq forest.ty e).2
    exact ⟨a,u,(fitsOne _ _).mp q⟩
  rintro ⟨a,rfl,g⟩
  exact ⟨_,⟨0,entry.mpr ⟨a,rfl⟩,fitsEmpty _⟩,(fitsOne _ _).mpr g⟩

theorem output {L g r p} :
    SuccessorStep.out (gates t v i) L g r p (answer z) →
      fits L (label v i z) ∧ g (point t z) := by
  rintro ⟨b,⟨c,⟨d,⟨k,⟨w,h⟩,e⟩,a⟩,_⟩,_⟩
  obtain ⟨rfl,h₁⟩ := codeEq forest.ty h
  obtain ⟨rfl,h₂⟩ := codeEq forest.tm h₁
  have same := (codeEq forest.tm (codeEq forest.tm h₂).2).2
  have q : z = w := ChildChoices.inject (Nat.succ.inj (congrArg Prod.fst same))
  subst w
  exact ⟨e,(fitsOne _ _).mp a⟩

def missing : Test where
  holds Y := ¬ ∀ z, Y (answer z)
  empty h := h key
  smaller e h q := h (fun x => e _ (q x))

noncomputable def policy (m t) := env m (guard (J m t))

theorem rejects (m t v) : ¬ (J (policy m t) (T t)).holds (diagonal t v 1) := by
  rw [layerJ]
  intro h
  have c : (handler (policy m t) (J (policy m t) t) missing).holds (gates t v 1) := by
    intro L X q g hj r _ p _ u
    have a := (output (u v)).1
    rw [label,if_pos rfl,fitsOne] at a
    have o : outside (guard (J m t)) X :=
      (q.2 (.inl a)).2.resolve_right (fun z => z.1 a)
    obtain ⟨S,n,b⟩ := o
    apply n
    intro k
    apply (MarkerChanges.independent m (guard (J m t)) t base _).mp
    apply (J _ _).smaller _ (hj _ b)
    rintro z ⟨i,w,rfl⟩
    exact ⟨_,(output (u i)).2,demands.mpr ⟨k,w⟩⟩
  exact h _ _ ((policy m t).all missing) _ c (fun i => returns.mpr ⟨i,rfl,i,rfl⟩)

theorem accepts (m t v) : (J (policy m t) (T t)).holds (diagonal t v 3) := by
  rw [layerJ]
  intro L Y _ g h
  have l : low (SuccessorStep.one 3) = ExactResources.nothing _ := by
    funext i;apply propext
    change 2*i = 3 ↔ False
    exact iff_false_intro (by omega)
  have q : (policy m t).permits (SuccessorStep.one 3) (guard (J m t)) :=
    ⟨by rw [l];exact m.all _,fun _ => ⟨l,.inr ⟨by change (1:Nat) ≠ 3;decide,rfl⟩⟩⟩
  apply Y.smaller _ (h _ _ q _ (allowed m t) _ (arr _ _).empty _ (payload _ _).empty)
  intro z u
  obtain ⟨i,rfl,w⟩ := returns.mp u
  have a : fits (SuccessorStep.one 3) (label v 3 i) := by
    unfold label
    split
    · exact (fitsOne _ _).mpr rfl
    exact fitsEmpty _
  exact ⟨0,⟨0,⟨_,⟨_,w,a⟩,(fitsOne _ _).mpr ⟨i,rfl⟩⟩,fitsEmpty _⟩,fitsEmpty _⟩

end F17.LocalCharges
