import FrontierResearch.KeyChanges.Project

/-! Both versions of the key project to the special token.
All other rows have separate, unchanged keys. -/
namespace F17.KeyChanges
open TraceRelabeling (forest Node leaf ask skip require)
open ExactResources (Bag single listRep bag fits fitsOne fitsEmpty table trace Value Env empty
  weight weightSum weightZero weightOne supply oneSupply addSupply zeroSupply noneV consB)
open SwappedModels (front)
open MarkerChanges (count Change free strict)
open MarkedObservations (member fitsMembers)
open scoped ChargedTests
open ChargedTests (Rates standard bill amount zeros test rigid)
variable {s t a b : Ty} {e d : Tm} {p : Bool} {x y z u v q : Node}
  {k l : Bag Node} {w : Bag Nat} {r : List Bool} {α : Nat → Bag Nat}

open SuccessorStep (SetD SetL Test Assign Policy J base arr allT sub call atType needs interp)
open MarkerChanges (Diff plus contra result choiceAt)
variable {m : Policy} {U R : Test} {σ : Assign} {X Y : SetD}

open MarkerChanges (root answer dummy gate leafDistinct)
open FiniteSpecialisation.Relative (T)
open ChildChoices (copy up low plain plainLow typeCopy applyCopy pull point below)
open ProperArguments (room Rows several offers keyEq)
open TraceSubsets (Select thin)
variable {f : Node → Node} {i : Nat} {B : Rows}

open SuccessorStep (layerJ handler payload codeEq)
open ProperArguments (matrix)
open ChildChoices (first imageAt)
open ExactResources (nothing)


open LocalCharges (tag)
variable {P : SetD} {G : SetD → Prop}

def down (G : SetD → Prop) := ∀ {X Y}, sub X Y → G Y → G X


noncomputable def oneKey (v : Node) (X : SetD) : SetD :=
  fun q => (q = v ∧ X (key 3)) ∨ (q ≠ v ∧ X (tag q))
noncomputable def bothKeys (v : Node) (X : SetD) : SetD :=
  fun q => (q = v ∧ (X (key 1) ∨ X (key 3))) ∨ (q ≠ v ∧ X (tag q))

theorem more (v) (h : sub X Y) : sub (bothKeys v X) (bothKeys v Y) := by
  rintro z (⟨a,b|b⟩|⟨a,b⟩)
  · exact .inl ⟨a,.inl (h _ b)⟩
  · exact .inl ⟨a,.inr (h _ b)⟩
  exact .inr ⟨a,h _ b⟩

def offer (v : Node) (P : SetD) (G : SetD → Prop) (g : down G) : Test where
  holds X := sub (bothKeys v X) P ∧ (X (key 3) → G (bothKeys v X))
  empty := ⟨by rintro _ (⟨_,h|h⟩|⟨_,h⟩) <;> contradiction,fun h => False.elim h⟩
  smaller h a := ⟨fun _ k => a.1 _ (more v h _ k),fun o => g (more v h) (a.2 (h _ o))⟩

structure Valid (U : Test) (v : Node) (P : SetD) (G : SetD → Prop) : Prop where
  bad : ¬ U.holds P
  missing : ∀ X, sub X P → ¬ X v → U.holds X
  down : down G
  safe : ∀ X, sub X P → G X → U.holds X

noncomputable def select (v : Node) (P : SetD) : SetD :=
  fun z => z = key 1 ∨ ∃ i, i ≠ v ∧ P i ∧ z = tag i

theorem notTag (i z) : key i ≠ tag z := by
  intro h
  have : 0 = z.1+1 := congrArg Prod.fst h
  omega

theorem firstAllowed (g : down G) (p : P v) : (offer v P G g).holds (select v P) := by
  have n : ¬ select v P (key 3) := by
    rintro (e|⟨i,_,_,e⟩)
    · exact (apart (by decide) keyChange).symm e
    exact notTag _ _ e
  refine ⟨?_,fun h => False.elim (n h)⟩
  rintro q (⟨rfl,_⟩|⟨_,a|⟨i,_,w,e⟩⟩)
  · exact p
  · exact False.elim (notTag _ _ a.symm)
  exact LocalCharges.inj e ▸ w

theorem safe (h : Valid U v P G) (q : (offer v P G h.down).holds X) :
    U.holds (oneKey v X) := by
  have s : sub (oneKey v X) (bothKeys v X) := by
    rintro i (⟨a,b⟩|k)
    · exact .inl ⟨a,.inr b⟩
    exact .inr k
  by_cases a : X (key 3)
  · exact U.smaller s (h.safe _ q.1 (q.2 a))
  apply h.missing _ (fun _ r => q.1 _ (s _ r))
  rintro (⟨_,b⟩|⟨b,_⟩)
  · exact a b
  exact b rfl

theorem sameImage (v X) :
    bothKeys v (plus X (key 1)) = bothKeys v (plus X (key 3)) := by
  funext q
  apply propext
  simp [bothKeys,plus,Ne.symm (notTag 1 q),Ne.symm (notTag 3 q)]

theorem decisive {g : down G}
    (d : Diff false (offer v P G g) X (key 1) (key 3)) :
    ¬ X (key 3) ∧ sub (bothKeys v (plus X (key 1))) P ∧
      ¬ G (bothKeys v (plus X (key 1))) := by
  have c : ¬ G (bothKeys v (plus X (key 1))) := by
    intro a
    apply d.2
    change sub _ _ ∧ (_ → G _)
    rw [← sameImage]
    exact ⟨d.1.1,fun _ => a⟩
  exact ⟨fun h => c (d.1.2 (.inl h)),d.1.1,c⟩

end F17.KeyChanges
