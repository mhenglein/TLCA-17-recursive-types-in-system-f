import FrontierResearch.KeyChanges.Signal

/-! There is a completely explicit final offer for minimal
failures. For arbitrary bad rows it suffices to use the test
that some projected row passes. -/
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

variable {K : SetD}

open SuccessorStep (program)
open TraceSubsets (monotone called)
open MarkerChanges (consFits)
variable {u' v' z' : Node}

open ProperArguments (allBad minimal)
variable {g : Node → Node}

theorem rowLess (h : sub X Y) (t f i) :
    sub (readRow t f X i) (readRow t f Y i) := fun _ w => h _ w

def missing (t : Ty) (f : Node → Node) (B : Rows) (X : SetD) :=
  ¬ ∀ i, sub (B i) (readRow t f X i)

theorem downMissing (t f B) : down (missing t f B) :=
  fun h a c => a (fun i z w => rowLess h t f i z (c i z w))

theorem validPack (a : Embeds 0 (T t) t e d) (s : Select e d f) (p : Pivot t e d v)
    (h : allBad (J m t) B) (g : down G)
    (u : ∀ X, projects m t f X B → ¬ G X) :
    Valid (J (mid m) t) v (pack t e f v B) G := by
  refine ⟨fun q => ?_,fun X b n => ?_,g,fun X b r => ?_⟩
  · obtain ⟨i,w⟩ := (packed a s p _ _).mp q
    exact h i w
  · exact Classical.byContradiction fun l => n (projection a s p b l).1
  exact Classical.byContradiction fun l => u X (projection a s p b l).2 r

def passes (m : Policy) (t : Ty) (f : Node → Node) (X : SetD) :=
  ∃ i, (J m t).holds (readRow t f X i)

theorem downPasses (m t f) : down (passes m t f) := by
  rintro X Y g ⟨i,h⟩
  exact ⟨_,(J m t).smaller (rowLess g _ _ i) h⟩

def Observed (m : Policy) (t : Ty) (e : Tm) (g f : Node → Node) (v z z' : Node)
    (w : Bag Nat) (r : List Bool) (B : Rows) (K : SetD) (O : Test) :=
  ∃ Y, Arrival (mid m) O t e g v z z' w r K Y ∧ Diff false O Y (key 1) (key 3) ∧
    ¬ Y (key 3) ∧ sub (bothKeys v (plus Y (key 1))) (pack t e f v B) ∧
    projects m t f (bothKeys v (plus Y (key 1))) B

theorem allRows (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r)
    (g₁ : Select e d g) (s : Select e d f) (h : allBad (J m t) B)
    (u : sub (pack t e f v B) K) :
    Observed m t e g f v z z' w r B K (offer v (pack t e f v B) _ (downPasses m t f)) := by
  have l := validPack a s p h (downPasses m t f) (by
    rintro X b ⟨i,d⟩;exact (b i).2.1 d)
  obtain ⟨Y,i,d,n,u,j⟩ := terminal o a p c g₁ l u
  refine ⟨_,i,d,n,u,fun b => ?_⟩
  have b₁ := subset a s p u b
  have b₂ := fun k => j ⟨b,k⟩
  exact ⟨b₁,b₂,fun q => q.2 _ b₁ b₂⟩

theorem exactRows (o : t.ok 0) (a : Embeds 0 (T t) t e d) (p : Pivot t e d v)
    (c : Delivery (T t) t e d (old t v) (new t v) (key 1) (key 3) q z z' k w r)
    (g₁ : Select e d g) (s : Select e d f) (h : ∀ i, minimal (J m t) (B i))
    (u : sub (pack t e f v B) K) :
    Observed m t e g f v z z' w r B K (offer v (pack t e f v B) _ (downMissing t f B)) := by
  have l := validPack a s p (fun i => (h i).1) (downMissing t f B) (by
    intro X b w;apply w;intro i;rw [(b i).2.2 (h i)];exact fun _ e => e)
  obtain ⟨Y,i,d,n,u,j⟩ := terminal o a p c g₁ l u
  refine ⟨_,i,d,n,u,fun b => ?_⟩
  have s₁ := subset a s p u b
  have s₂ := Classical.byContradiction j b
  have eq : readRow t f (bothKeys v (plus Y (key 1))) b = B b :=
    funext fun z => propext ⟨s₁ z,s₂ z⟩
  rw [eq]
  exact ⟨fun _ a => a,(h _).1,fun _ => rfl⟩

end F17.KeyChanges
