import FrontierResearch.TraceRelabeling.Bags

/-! The term slot transports single observations. In the type
slot an observation can expand into an arbitrary multiset. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]

structure Link (w v : Web) where
  term : w.D → v.D
  label : w.L → Bag v.L
  arrow : ∀ l q, term (w.tm.code l q) = v.tm.code (image term l) (term q)
  poly : ∀ l q, term (w.ty.code l q) = v.ty.code (flat label l) (term q)

def Offers (g : A → Bag B) (f : Hom R S) (x : Value A R) (y : Value B S) :=
  ∀ a r, x a r → supply y (g a) (f.act r)
def Sends (g : A → B) (f : Hom R S) (x : Value A R) (y : Value B S) :=
  ∀ a r, x a r → y (g a) (f.act r)

theorem supplies {g : A → Bag B} {f : Hom R S} {x y} (h : Offers g f x y)
    {l r} (a : supply x l r) : supply y (flat g l) (f.act r) := by
  obtain ⟨u,rfl⟩ := listRep l
  induction u generalizing r with
  | nil =>
    rw [show r = 0 from a,f.empty]
    rfl
  | cons b l ih =>
    obtain ⟨i,j,c,d,rfl⟩ := (show gather x (b::l) r from a)
    rw [← consB,flatAdd,flatOne,addSupply]
    exact ⟨_,_,h _ _ c,ih d,(f.sum _ _).symm⟩

theorem singleOffers {g : A → B} {f : Hom R S} {x y} (h : Sends g f x y) :
    Offers (fun a => single (g a)) f x y :=
  fun _ _ k => (oneSupply _ _ _).mpr (h _ _ k)

theorem suppliesOne {g : A → B} {f : Hom R S} {x y} (h : Sends g f x y)
    {l r} (a : supply x l r) : supply y (image g l) (f.act r) :=
  supplies (singleOffers h) a

open ExactResources (liftV fresh ap absV unroll freshCost)

theorem lifted {g : A → Bag B} {f : Hom R S} {x y} (h : Offers g f x y)
    {U V : Type} [Cost U] [Cost V] (b : Hom U V) :
    Offers g (both f b) (fun a p => x a p.1 ∧ p.2 = 0) (fun a p => y a p.1 ∧ p.2 = 0) := by
  rintro a ⟨r,u⟩ ⟨p,z⟩
  change u = 0 at z
  subst u
  let j : Hom S (S × V) := ⟨fun s => (s,0),rfl,fun _ _ => Prod.ext rfl (addZero _).symm⟩
  have t : Sends id j y (fun a p => y a p.1 ∧ p.2 = 0) := fun _ _ k => ⟨k,rfl⟩
  have v := suppliesOne t (h _ _ p)
  have e : image id (g a) = g a := by
    obtain ⟨l,z⟩ := listRep (g a)
    rw [← z,imageList,List.map_id]
  rw [e] at v
  change supply _ _ (f.act r,b.act 0)
  rw [b.empty]
  exact v

theorem under {g : A → B} {f : Hom R S} {x y} (h : Sends g f x y)
    (b : Hom (Bag J) (Bag K)) :
    Sends g (both f b) (liftV J x) (liftV K y) := by
  rintro a ⟨r,u⟩ ⟨p,z⟩
  change u = 0 at z
  subst u
  exact ⟨h _ _ p,b.empty⟩

theorem introduced (g : A → Bag B) (f : Hom R S) :
    Offers g (both f (many g)) (fresh A R) (fresh B S) := by
  rintro a _ rfl
  rw [freshCost]
  exact Prod.ext f.empty (flatOne _ _)

theorem applied {a : Slot A J} {b : Slot B K} {p : J → K} {g : A → Bag B}
    (m : ∀ l t, p (a.code l t) = b.code (flat g l) (p t))
    {f : Hom R S} {x y u v} (h : Sends p f x y) (s : Offers g f u v) :
    Sends p f (ap a x u) (ap b y v) := by
  rintro q _ ⟨l,i,j,k,d,rfl⟩
  have e := h _ _ k
  rw [m] at e
  exact ⟨_,_,_,e,supplies s d,(f.sum _ _).symm⟩

theorem bound {a : Slot A J} {b : Slot B K} {p : J → K} {g : A → Bag B}
    (m : ∀ l t, p (a.code l t) = b.code (flat g l) (p t))
    {f : Hom R S} {x y} (h : Sends p (both f (many g)) x y) :
    Sends p f (absV a x) (absV b y) := by
  intro q r
  conv => lhs; rw [← a.eta q]
  conv => rhs; rw [← a.eta q]
  rw [m,unroll,unroll]
  exact h _ _

end F17.TraceRelabeling
