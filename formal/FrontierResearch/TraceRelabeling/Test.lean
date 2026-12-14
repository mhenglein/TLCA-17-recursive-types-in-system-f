import FrontierResearch.TraceRelabeling.Two

/-! These answers cannot be separated by just grades or charged
tests before mapping. An address with a genuine term slot also
defeats the collision under every map. -/
namespace F17.TraceRelabeling
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
variable {w v : Web}
open FiniteSpecialisation.Relative (T)
open ExactResources (fits fitsOne fitsEmpty init Policy)

open ChargedTests (Menu interp test weak)

open ExactResources (Grade weight weightZero weightOne weightSum)
theorem grade (g : Grade w) (k u x y i z a b) :
    g.term (output w k u x y i z a b) = g.term (input w k u x y i z) := by
  have h l p : g.term (w.tm.code l p) = g.term p - weight g.term l := by
    have := g.app l p; omega
  have j l p : g.term (w.ty.code l p) = g.term p - weight g.label l := by
    have := g.inst l p;omega
  simp only [input,output,endAt,nextNode,ask,skip,require,h,j,weightSum,weightOne,weightZero]
  omega

def agrees (w : Web) (p q : w.D) :=
  (∀ g : Grade w, g.term q = g.term p) ∧
    ∀ (R : Type) [Cost R] (m : Menu w R) r, test m (T Jty) p r ↔ test m Jty q r

theorem before (k u x y i z) {a b : w.D} (n : a ≠ b) :
    agrees w (input w k u x y i z) (output w k u x y i z a b) :=
  ⟨fun g => grade g _ _ _ _ _ _ _ _,fun _ _ m => sameCost m k u x y i z n⟩

theorem after (m : Link w v) (k u x y i z) {a b : w.D} (n : m.term a ≠ m.term b) :
    agrees v (m.term (input w k u x y i z)) (m.term (output w k u x y i z a b)) := by
  unfold input output
  rw [mapNode,mapStart,mapEnd,imageAdd,imageOne,imageOne]
  simp only [ask,m.arrow,imageOne,mapStart,mapNode]
  exact before _ _ _ _ _ _ n

theorem stillDifferent (m : Link forest v) (z y : Nat) :
    m.term (ask forest (leaf z) (leaf z)) ≠ m.term (leaf y) := by
  have h : skip forest (leaf y) = leaf y := by
    have b := (bottom tm)
    have c := tm.s.eta 0
    rw [b.1,b.2] at c
    exact Prod.ext rfl (Prod.ext rfl c)
  have u := congrArg m.term h
  rw [skip,m.arrow,imageNil] at u
  intro e
  rw [ask,m.arrow,imageOne] at e
  have k := congrArg v.tm.arg (e.trans u.symm)
  rw [v.tm.left,v.tm.left] at k
  exact ExactResources.singleNe _ k

theorem resistant (m : Link forest v) (k u x y i z j) :
    agrees v (m.term (input forest k u x y i (leaf z)))
      (m.term (output forest k u x y i (leaf z) (ask forest (leaf z) (leaf z)) (leaf j))) :=
  after m _ _ _ _ _ _ (stillDifferent m z j)


noncomputable def merge : Link forest forest := map (fun _ => 0) single

def recognises (w : Web) (p q) :=
  ∀ m : Policy w, ExactResources.interp m (T Jty) (init w) p ↔
    ExactResources.interp m Jty (init w) q

theorem turns {k u x y i z a b} (m : Link w v) {k' u' i'}
    (r : m.label k = single k') (g : m.label u = single u') (f : m.label i = single i')
    (j : u' ≠ k') (h : i' ≠ k') (e : m.term a = m.term b) :
    ¬ recognises v (m.term (input w (single k) (single u) x y (single i) z))
      (m.term (output w (single k) (single u) x y (single i) z a b)) := by
  intro o
  have p := o (atOnly v k')
  unfold input output at p
  rw [mapNode,flatOne,r,flatOne,g,mapEnd,imageAdd,imageOne,ask,m.arrow,imageOne,e,
    mapStart,flatOne,f] at p
  exact failure j _ _ _ _ _ (p.mpr (pays h _ _ _ _ _))

theorem afterMerge (k u x y i z a b : Nat) (j : u ≠ k) (h : i ≠ k) :
    ¬ recognises forest
      (merge.term (input forest (single k) (single u) (leaf x) (leaf y) (single i) (leaf z)))
      (merge.term (output forest (single k) (single u) (leaf x) (leaf y) (single i)
        (leaf z) (leaf a) (leaf b))) :=
  turns (w := forest) (v := forest) (k := k) (u := u) (i := i) (x := leaf x)
    (y := leaf y) (z := leaf z) (a := leaf a) (b := leaf b) merge (k' := k) (u' := u) (i' := i) rfl rfl rfl j h
    ((replaceLeaf (fun _ => 0) single a).trans (replaceLeaf (fun _ => 0) single b).symm)

theorem witness (k u x y i z a b : Nat) (j : u ≠ k) (h : i ≠ k) (e : a ≠ b) :
    let p := input forest (single k) (single u) (leaf x) (leaf y) (single i) (leaf z)
    let q := output forest (single k) (single u) (leaf x) (leaf y) (single i)
      (leaf z) (leaf a) (leaf b)
    agrees forest p q ∧ ¬ recognises forest (merge.term p) (merge.term q) ∧
    ∀ c d, Embeds 0 (T Jty) Jty c d → ¬ trace forest c d p q := by
  intro p q
  have t := afterMerge k u x y i z a b j h
  refine ⟨before _ _ _ _ _ _ (fun g => e (congrArg Prod.fst g)),t,?_⟩
  intro c d u v
  exact t (ExactResources.admits u (maps merge v))

end F17.TraceRelabeling
