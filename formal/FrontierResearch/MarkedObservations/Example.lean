import FrontierResearch.MarkedObservations.Prune

/-! A head-preserving web and an open continuation retraction.
The chosen input token occurs at three positions of the transport. -/
namespace F17.MarkedObservations
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag bag single listRep Pred Assignment Value Env fits fitsAt
  fitsOne fitsEmpty supports offer present presented tag val raw table trace
  provided provides presentSupports offerSupport noneV nothing empty step init)
open ExactResources.Cost

variable {H : Heads}

open ExactResources (Counts existsSlot counted naturals)

def byHead {A : Type} (s : Slot A Nat) : Slot A (Nat × Nat) where
  code l p := (p.1,s.code l p.2)
  arg p := s.arg p.2
  result p := (p.1,s.result p.2)
  left _ _ := s.left _ _
  right _ _ := Prod.ext rfl (s.right _ _)
  eta _ := Prod.ext rfl (s.eta _)

noncomputable def exampleHeads : Heads where
  w := ⟨Nat × Nat,Nat,byHead (Classical.choice (existsSlot (counted naturals naturals))),
    byHead (Classical.choice (existsSlot naturals))⟩
  name := Prod.fst
  stamp := 0
  onto i := ⟨(i,0),rfl⟩
  arr _ := rfl
  gen _ := rfl

def body (s : Ty) := Ty.arr (.arr (s.liftAt 0) (.var 0)) (.var 0)
def C (s : Ty) := Ty.all (body s)
def encode (s) := Tm.lam s (.gen (.lam (.arr (s.liftAt 0) (.var 0)) (.app (.var 0) (.var 1))))
def decode (s) := Tm.lam (C s) (.app (.inst (.var 0) s) (.lam s (.var 0)))

theorem ctrl {s : Ty} (o : s.ok 0) : Embeds 0 s (C s) (encode s) (decode s) := by
  have g : (C s).ok 0 := ⟨⟨Ty.up o _,Nat.zero_lt_succ _⟩,Nat.zero_lt_succ _⟩
  refine ⟨o,g,.lam o (.gen (.lam ⟨Ty.up o _,Nat.zero_lt_succ _⟩ (.app (.var rfl) (.var rfl)))),?_,?_⟩
  · have y : Has 0 [C s] (.var 0) (.all (body s)) := .var rfl
    have v := Has.inst y o
    change Has _ _ _ (.arr (.arr (Ty.put 0 s (s.liftAt 0)) s) s) at v
    rw [Ty.cancel] at v
    exact .lam g (.app v (.lam o (.var rfl)))
  unfold LeftInv decode encode
  exact (FiniteSpecialisation.Check.norm 8 _).property

def wrapped (H : Heads) (p) :=
  H.w.ty.code 0 (ask H (ask H p p) p)

theorem overlaps (H : Heads) (p s) {u : SetN} (l : u (H.name p)) :
    ¬ apart H u (C s) (wrapped H p) := by
  intro h
  rw [C,wrapped,apart,H.w.ty.right,body,apart] at h
  apply h.2.2.1 _ l (ask H p p)
  · simp only [wants,ask,H.w.tm.left]
    exact ⟨[_],rfl,List.mem_cons_self⟩
  · have g := H.arr (ask H p p)
    rw [ask,H.w.tm.right] at g
    rw [g]
    exact ⟨_,.root⟩
  rw [ask,H.w.tm.right]
  exact ⟨_,.root⟩


open ExactResources (query unroll oneSupply zeroSupply)

theorem sendToken (H : Heads) (s p) :
    table H.w (encode s) (wrapped H p) (single p) := by
  rw [← query,step,raw,encode,ExactResources.lam,wrapped,val,unroll,val,ask,unroll,val,val]
  let R := Bag H.w.D
  let x := (H.w.tm.code (single p) p)
  let v : R × Bag H.w.L := (single p,0)
  refine ⟨single p,0 + (0,single x),(v,0),?_,?_,?_⟩
  · rw [zeroAdd];rfl
  · rw [oneSupply]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  rw [zeroAdd]
  exact Prod.ext (zeroAdd _) (addZero _)

theorem takeToken (H : Heads) (s p) :
    table H.w (decode s) p (single (wrapped H p)) := by
  rw [← query,step,raw,decode,ExactResources.lam,val,val,val]
  refine ⟨single (ask H p p),single (wrapped H p),0,?_,?_,addZero _⟩
  · exact ⟨0,single (wrapped H p),0,rfl,(zeroSupply _ _).mpr rfl,addZero _⟩
  rw [oneSupply,val,ask,unroll,val]
  rfl

theorem tracked (H : Heads) (s p) :
    trace H.w (encode s) (decode s) p (wrapped H p) :=
  ⟨sendToken H s p,0,by rw [addZero]; exact takeToken H s p,(zeroSupply _ _).mpr rfl⟩

end F17.MarkedObservations
