import FrontierResearch.ChurchDepth.Store

/-! The child determines the transformed token and the bag of all children. Each domain reverses the direction. -/
namespace F17.ChurchDepth
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open TraceRelabeling (require ask skip nextNode endAt forest Node Hom)
open FiniteSpecialisation.Relative (T a)
open FamilyTraces (makes)
open Tm
open ExactResources (push shift unroll liftV fresh freshCost)
open FamilyPrices.Fold (Event Many child pack count fires inverse returns free retH retB retD retC)
open PackageDepth.Body (D)
variable {R : Type} [Cost R] {W : Web}

open FamilyPrices.Fold (B C H)
open TraceRelabeling (image imageOne imageAdd flat flatOne flatAdd)
variable {P : Event W}

def fixed (W : Web) (P : Event W) :=
  ∃ (f : W.D → W.D) (g : W.D → Bag W.D), ∀ a b k, P a b k → b = f a ∧ k = g a

theorem uniqueAt {a b c k l} (h : fixed W P) (v : P a b k) (w : P a c l) :
    b = c ∧ k = l := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨(h _ _ _ v).1.trans (h _ _ _ w).1.symm,(h _ _ _ v).2.trans (h _ _ _ w).2.symm⟩

theorem uniqueMany {f : W.D → W.D} {g : W.D → Bag W.D}
    (h : ∀ a b k, P a b k → b = f a ∧ k = g a)
    {i j k} (v : Many W P i j k) : j = image f i ∧ k = flat g i := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    obtain ⟨rfl,rfl⟩ := h _ _ _ a
    rw [imageAdd,imageOne,flatAdd,flatOne,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem swapped {i j k} (v : Many W P i j k) : Many W (inverse W P) j i k := by
  induction v with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

theorem domBack (v : fixed W P) : fixed W (inverse W (FamilyPrices.Fold.D W P)) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.tm.code (image f (W.tm.arg a)) (W.tm.result a),
    fun a => flat g (W.tm.arg a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := uniqueMany h m
    simp only [Slot.left,Slot.right,and_self]

theorem domNext (v : fixed W (inverse W P)) : fixed W (FamilyPrices.Fold.D W P) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.tm.code (image f (W.tm.arg a)) (W.tm.result a),
    fun a => flat g (W.tm.arg a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := uniqueMany h (swapped m)
    simp only [Slot.left,Slot.right,and_self]

theorem bindNext (v : fixed W P) : fixed W (B W P) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.ty.code (W.ty.arg a) (f (W.ty.result a)),
    fun a => g (W.ty.result a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := h _ _ _ m
    simp only [Slot.left,Slot.right,and_self]

theorem bindBack (v : fixed W (inverse W P)) : fixed W (inverse W (B W P)) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.ty.code (W.ty.arg a) (f (W.ty.result a)),
    fun a => g (W.ty.result a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := h _ _ _ m
    simp only [Slot.left,Slot.right,and_self]

theorem codNext (v : fixed W P) : fixed W (C W P) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.tm.code (W.tm.arg a) (f (W.tm.result a)),
    fun a => g (W.tm.result a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := h _ _ _ m
    simp only [Slot.left,Slot.right,and_self]

theorem codBack (v : fixed W (inverse W P)) : fixed W (inverse W (C W P)) := by
  obtain ⟨f,g,h⟩ := v
  refine ⟨fun a => W.tm.code (W.tm.arg a) (f (W.tm.result a)),
    fun a => g (W.tm.result a),?_⟩
  intro a b k u
  cases u with
  | move z m =>
    obtain ⟨rfl,rfl⟩ := h _ _ _ m
    simp only [Slot.left,Slot.right,and_self]

theorem fixedEvent (v : fixed W P) : fixed W (event W P) :=
  bindNext (domNext (codBack (domBack
    (bindNext (domNext (bindBack (domBack (codNext v))))))))

def project (W : Web) : Event W :=
  fun x y k => y = W.tm.result (W.ty.result x) ∧ k = single x

theorem deterministic (W : Web) : fixed W (event W (project W)) :=
  fixedEvent ⟨_,_,fun _ _ _ h => h⟩

end F17.ChurchDepth
