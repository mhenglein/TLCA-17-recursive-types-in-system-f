import FrontierResearch.TraceSubsets.Results

/-! Reserve the odd labels for a new choice. Term and type
slots that are not visited at this type are left intact. -/
namespace F17.ChildChoices
open SuccessorStep
open ExactResources (Web Bag single bag fits fitsOne fitsAt fitsEmpty nothing listRep
  Trivial Value offer val ap Slot supply Pred)
open TraceRelabeling (forest Node leaf ask skip require)
open MarkedObservations (member fitsMembers)
open SwappedModels (front add next)
open FiniteSpecialisation.Relative (T a)
open Tm

variable {A B : Type} {s t : Ty}
open TraceSubsets (Select thin consts Drive project)
open TraceRelabeling (Link image imageList)
open ExactResources (counted naturals)

noncomputable def stamp (x : Node) : Nat := (counted naturals (counted naturals naturals)).choose x
theorem inject : Function.Injective stamp :=
  (counted naturals (counted naturals naturals)).choose_spec

noncomputable def markAt (x : Node) := 2 * stamp x + 1
def low (L : SetL) : SetL := fun n => L (2*n)
def plain (L : SetL) : SetL := fun n => ∃ k, L k ∧ n = 2*k
def full (L : SetL) := ∀ x, L (markAt x)

theorem markEq {x y} (e : markAt x = markAt y) : x = y := by
  unfold markAt at e
  exact inject (by omega)

theorem noMark (L : SetL) (x) : ¬ plain L (markAt x) := by
  rintro ⟨k,_,h⟩;unfold markAt at h;omega

theorem plainLow (L) : low (plain L) = L := by
  funext n;apply propext
  constructor
  · rintro ⟨k,h,e⟩
    rwa [show n = k by omega]
  exact fun h => ⟨n,h,rfl⟩

def pushSet (g : Node → Node) (x : SetD) : SetD :=
  fun z => ∃ u, x u ∧ z = g u

theorem copies {A B : Type} (g : A → B) (x : Pred B) (k) :
    fits x (image g k) ↔ fits (fun a => x (g a)) k := by
  obtain ⟨l,rfl⟩ := listRep k
  simp [imageList,fitsAt]

noncomputable def rename (g : Nat → Nat) : Ty → Node → Node
  | .var _, z => z
  | .arr a b, z => forest.tm.code (image (rename g a) (forest.tm.arg z))
      (rename g b (forest.tm.result z))
  | .all b, z => forest.ty.code (image g (forest.ty.arg z))
      (rename g b (forest.ty.result z))

noncomputable abbrev copy := rename (fun n => 2*n)
noncomputable abbrev restore := rename (fun n => n/2)
noncomputable abbrev up (t) := pushSet (copy t)

theorem twice {g h : A → A} (e : ∀ x, h (g x) = x) (k) :
    image h (image g k) = k := by
  obtain ⟨l,rfl⟩ := listRep k
  rw [imageList,imageList,List.map_map,show h ∘ g = id from funext e,List.map_id]

theorem back (t z) : restore t (copy t z) = z := by
  unfold restore copy
  induction t generalizing z with
  | var => rfl
  | arr a b i j =>
    rw [rename,rename,forest.tm.left,forest.tm.right,twice i,j,forest.tm.eta]
  | all b i =>
    have h (n : Nat) : (2*n)/2 = n := by omega
    rw [rename,rename,forest.ty.left,forest.ty.right,twice (g:=fun n => 2*n) (h:=fun n => n/2) h,i,forest.ty.eta]

theorem copied (t) : Function.Injective (copy t) := by
  intro x y e
  simpa only [back] using congrArg (restore t) e

theorem pull (t x) : (fun z => up t x (copy t z)) = x := by
  funext z;apply propext
  constructor
  · rintro ⟨u,p,e⟩
    rwa [copied t e]
  exact fun h => ⟨_,h,rfl⟩


theorem applyCopy (a b x y) :
    call (up (.arr a b) x) y = up b (call x (fun z => y (copy a z))) := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨w,h,r⟩,p⟩
    rw [copy,rename] at r
    obtain ⟨rfl,rfl⟩ := codeEq forest.tm r
    exact ⟨_,⟨_,by rwa [forest.tm.eta],(copies _ _ _).mp p⟩,rfl⟩
  rintro ⟨w,⟨k,h,p⟩,rfl⟩
  refine ⟨_,⟨_,h,?_⟩,(copies _ _ _).mpr p⟩
  rw [copy,rename,forest.tm.left,forest.tm.right]

theorem typeCopy (b x L) :
    atType (up (.all b) x) L = up b (atType x (low L)) := by
  funext z;apply propext
  constructor
  · rintro ⟨k,⟨w,h,r⟩,p⟩
    rw [copy,rename] at r
    obtain ⟨rfl,rfl⟩ := codeEq forest.ty r
    exact ⟨_,⟨_,by rwa [forest.ty.eta],(copies (fun n => 2*n) L _).mp p⟩,rfl⟩
  rintro ⟨w,⟨k,h,p⟩,rfl⟩
  refine ⟨_,⟨_,h,?_⟩,(copies (fun n => 2*n) _ _).mpr p⟩
  rw [copy,rename,forest.ty.left,forest.ty.right]

end F17.ChildChoices
