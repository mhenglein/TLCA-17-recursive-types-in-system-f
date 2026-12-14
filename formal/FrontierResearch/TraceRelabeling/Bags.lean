import FrontierResearch.ChargedTests.Result

/-! Replacing each type label by a possibly empty list of labels
is additive on demand bags. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]

structure Hom (R S : Type) [Cost R] [Cost S] where
  act : R → S
  empty : act 0 = 0
  sum : ∀ x y, act (x+y) = act x + act y

def both (f : Hom R S) {U V : Type} [Cost U] [Cost V] (g : Hom U V) :
    Hom (R × U) (S × V) :=
  ⟨fun p => (f.act p.1,g.act p.2),Prod.ext f.empty g.empty,
    fun _ _ => Prod.ext (f.sum _ _) (g.sum _ _)⟩

def collect (g : A → Bag B) : List A → Bag B
  | [] => 0
  | a::l => g a + collect g l

theorem collectPerm (g : A → Bag B) {l u} (h : List.Perm l u) :
    collect g l = collect g u := by
  induction h with
  | nil => rfl
  | cons a _ i => rw [collect,collect,i]
  | swap => rw [collect,collect,collect,collect,← assoc,← assoc,comm (g _) (g _)]
  | trans _ _ f h => exact f.trans h

def flat (g : A → Bag B) (l : Bag A) : Bag B :=
  Quotient.liftOn l (collect g) (fun _ _ p => collectPerm g p)

@[simp] theorem flatNil (g : A → Bag B) : flat g 0 = 0 := rfl
@[simp] theorem flatOne (g : A → Bag B) (a) : flat g (single a) = g a := addZero _
theorem flatList (g : A → Bag B) (l : List A) : flat g (bag l) = collect g l := rfl

theorem flatAdd (g : A → Bag B) (l r) : flat g (l+r) = flat g l + flat g r := by
  obtain ⟨x,rfl⟩ := listRep l
  obtain ⟨y,rfl⟩ := listRep r
  change collect g (x++y) = collect g x + collect g y
  induction x with
  | nil => simp [collect]
  | cons a l ih => rw [List.cons_append,collect,collect,ih,assoc]

def many (g : A → Bag B) : Hom (Bag A) (Bag B) := ⟨flat g,rfl,flatAdd g⟩
def image (f : A → B) := flat (fun a => single (f a))

@[simp] theorem imageNil (f : A → B) : image f 0 = 0 := rfl
@[simp] theorem imageOne (f : A → B) (a) : image f (single a) = single (f a) := flatOne _ _
theorem imageAdd (f : A → B) (l r) : image f (l+r) = image f l + image f r := flatAdd _ _ _
theorem imageList (f : A → B) (l) : image f (bag l) = bag (List.map f l) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [← consB,imageAdd,imageOne,ih,consB,List.map_cons]

end F17.TraceRelabeling
