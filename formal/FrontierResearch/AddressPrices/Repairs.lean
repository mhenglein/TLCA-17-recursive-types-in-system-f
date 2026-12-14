import FrontierResearch.AddressPrices.Choice

/-! A coded identity argument preserves any price set. It
prevents a collision with a leaf under every web map. -/
namespace F17.AddressPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost

variable {A B J K R S : Type} [Cost R] [Cost S]
open TraceRelabeling (imp Node leaf forest Link nextNode endAt ask start skip input output)
variable {w : Web}

open TraceRelabeling (require)

def stored (w : Web) (t) := ask w (ask w t t) t

variable (b : Reading w R)

theorem stores (t) : b.obs (stored w t) = b.obs t := by
  rw [stored,askAt,askAt,roll]

theorem readLabel (k t) : b.obs (require w (single k) t) = imp (b.tag k) (b.obs t) := by
  rw [require,b.typeEq,one]

theorem readSource (k u x y p) : b.obs (source w k u x y p) =
    layer (b.tag k) (b.tag u) (b.obs x) (b.obs y) (b.obs p) := by
  rw [source,nextNode,readLabel,askAt,readLabel,askAt,skipAt,skipAt,skipAt]
  rfl

theorem readTarget (k u x y p a) : b.obs (target w k u x y p a) =
    diagram (b.tag k) (b.tag u) (b.obs x) (b.obs y) (b.obs p) (b.obs a) := by
  rw [target,endAt,b.typeEq,skipZero,b.termEq,two,askAt,askAt,readSource]
  rfl

theorem onOld (k u x y p) :
    b.obs (source w k u x y p) = b.obs (target w k u x y p (stored w p)) := by
  rw [readSource,readTarget,stores,earlier]

theorem onNew (k u x y p) :
    b.obs (source w k u x y p) =
      b.obs (target w k u x y p (stored w (require w (single u) x))) := by
  rw [readSource,readTarget,stores,readLabel,later]

variable {v : Web}
open TraceRelabeling (flat image)

theorem carrying (m : Link w v) (c : Reading v R) (x : Bag w.D) :
    supply (fun p => c.obs (m.term p)) x = supply c.obs (image m.term x) := by
  obtain ⟨l,rfl⟩ := listRep x
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext r
    rw [← consB,TraceRelabeling.imageAdd,TraceRelabeling.imageOne,addSupply,addSupply,ih]
    simp only [oneSupply]

theorem paying (m : Link w v) (c : Reading v R) (x : Bag w.L) :
    supply (fun p => supply c.tag (m.label p)) x = supply c.tag (flat m.label x) := by
  obtain ⟨l,rfl⟩ := listRep x
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext r
    rw [← consB,TraceRelabeling.flatAdd,TraceRelabeling.flatOne,addSupply,addSupply,ih]
    simp only [oneSupply]

def back (m : Link w v) (c : Reading v R) : Reading w R where
  obs p := c.obs (m.term p)
  tag p := supply c.tag (m.label p)
  termEq l p := by rw [m.arrow,c.termEq,carrying]
  typeEq l p := by rw [m.poly,c.typeEq,paying]

theorem separated (m : Link forest v) (t : Node) (j) :
    m.term (stored forest t) ≠ m.term (leaf j) := by
  have h : skip forest (leaf j) = leaf j := by
    have d := TraceRelabeling.bottom TraceRelabeling.tm
    have e := TraceRelabeling.tm.s.eta 0
    rw [d.1,d.2] at e
    exact Prod.ext rfl (Prod.ext rfl e)
  have u := congrArg m.term h
  rw [skip,m.arrow,TraceRelabeling.imageNil] at u
  intro e
  rw [stored,ask,m.arrow,TraceRelabeling.imageOne] at e
  have k := congrArg v.tm.arg (e.trans u.symm)
  rw [v.tm.left,v.tm.left] at k
  exact ExactResources.singleNe _ k

end F17.AddressPrices
