import FrontierResearch.ChildRequests.Capacity

/-! Opening the first slot of f applied to an argument. One fixed value is supplied each time, with no determinism or finiteness assumption on the value. -/
namespace F17.ChildRequests
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost oneSupply zeroSupply addSupply listRep
  liftV shift fresh push absV unroll freshCost)
open ExactResources.Cost
open TraceRelabeling (skip ask require forest leaf)
variable {R A B : Type} [Cost R] {W : Web}

variable (W : Web) (J : Slot A W.D)

def demand (z : W.D) (l) := skip W (J.code l z)
def marks (a : A) (z : W.D) : Marks W.D :=
  ⟨demand W J z (single a),demand W J z 0,demand W J z (single a + single a)⟩

theorem separate (a z) : (marks W J a z).little ≠ (marks W J a z).main := by
  intro h
  have v := congrArg (fun q => J.arg (W.tm.result q)) h
  simp only [marks,demand,skip,Slot.right,Slot.left] at v
  exact ExactResources.singleNe a v.symm

def port (v : Value A R) : Value W.D (R × Bag W.D) :=
  fun t c => ∃ l, supply v l c.1 ∧ c.2 = single (W.tm.code (W.tm.arg t) (J.code l (W.tm.result t)))

variable {W J} {v : Value A R} {z : W.D} {a : A}

theorem pushOne {l : Bag A} {r} (h : supply v l r) :
    port W J v (skip W z) (r,single (demand W J z l)) :=
  ⟨l,h,by simp only [demand,skip,Slot.left,Slot.right]⟩

theorem pullOne {r k t} (u : port W J v t (r,copies (marks W J a z).main k)) :
    k = 1 ∧ t = skip W z ∧ v a r := by
  obtain ⟨l,h,e⟩ := u
  obtain ⟨b,d⟩ := one e.symm
  have x := congrArg W.tm.arg b
  have y := congrArg W.tm.result b
  simp only [marks,demand,skip,Slot.left,Slot.right] at x y
  have j := congrArg J.arg y
  have o := congrArg J.result y
  simp only [Slot.left,Slot.right] at j o
  subst l
  exact ⟨d,by rw [← W.tm.eta t,x,o];rfl,(oneSupply _ _ _).mp h⟩

theorem pull {r k b} (u : supply (port W J v) b (r,copies (marks W J a z).main k)) :
    b = copies (skip W z) k ∧ supply v (copies a k) r := by
  obtain ⟨l,rfl⟩ := listRep b
  induction l generalizing k r with
  | nil =>
    obtain ⟨rfl,m⟩ := Prod.mk.inj (show (r,copies (marks W J a z).main k) = (0,0) from u)
    obtain rfl := vanish m.symm
    exact ⟨rfl,rfl⟩
  | cons t l ih =>
    rw [← ExactResources.consB] at u
    simp only [addSupply,oneSupply] at u
    obtain ⟨⟨p,x⟩,⟨q,y⟩,s,t',e⟩ := u
    obtain ⟨rfl,b⟩ := Prod.mk.inj e
    obtain ⟨i,j,rfl,rfl,rfl⟩ := summand b
    obtain ⟨rfl,rfl,g⟩ := pullOne s
    obtain ⟨f,h⟩ := ih t'
    rw [Nat.add_comm 1,copies,copies,← ExactResources.consB,f]
    exact ⟨rfl,(addSupply _ _ _ _).mpr ⟨_,_,(oneSupply _ _ _).mpr g,h,rfl⟩⟩

theorem straight {k r} (h : supply v (copies a k) r) (z : W.D) :
    supply (port W J v) (copies (skip W z) k) (r,copies (marks W J a z).main k) := by
  induction k generalizing r with
  | zero =>
    have : r = 0 := h
    subst r
    rfl
  | succ k ih =>
    rw [copies,addSupply] at h
    obtain ⟨i,j,u,w,rfl⟩ := h
    rw [copies,copies]
    simp only [addSupply,oneSupply]
    exact ⟨_,_,pushOne u,ih w,rfl⟩

theorem flexible (v : Value A R) (a : A) (z : W.D) :
    perCall (marks W J a z) 1 (port W J v) := by
  intro b r k y n
  obtain ⟨rfl,e⟩ := pull y
  refine ⟨n,?_⟩
  rw [show k = k-2+2 by omega,change,Nat.add_sub_cancel,← plus]
  rw [show k = k-2+2 by omega,← plus,addSupply] at e
  obtain ⟨i,j,u,s,rfl⟩ := e
  rw [addSupply]
  refine ⟨(i,copies _ (k-2)),(j,single _ + single _),straight u z,?_,rfl⟩
  simp only [copies,addZero] at s ⊢
  simp only [addSupply,oneSupply]
  exact ⟨_,_,pushOne (l := 0) (r := 0) rfl,pushOne s,Prod.ext (zeroAdd _) rfl⟩

end F17.ChildRequests
