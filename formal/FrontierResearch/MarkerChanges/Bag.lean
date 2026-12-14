import FrontierResearch.MarkerChanges.Transfer

/-! Edit one member of a finite multiset, even among repeats. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

def many (D : Edit A) : Edit (Bag A) := fun p u v =>
  ∃ x y l, D p x y ∧ u = single x + l ∧ v = single y + l

def fork (D : Edit A) (E : Edit B) : Edit (A × B) := fun p u v =>
  (D p u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ E p u.2 v.2)

structure Sums [Cost R] (H : Edit R) : Prop where
  zero : ∀ {p r}, ¬ H p 0 r
  plus : ∀ {p r s t}, H p (r+s) t ↔
    (∃ r', H p r r' ∧ t = r'+s) ∨ ∃ s', H p s s' ∧ t = r+s'

theorem one {x y : A} : many D p (single x) (single y) ↔ D p x y := by
  constructor
  · rintro ⟨a,b,c,q,e,w⟩
    rcases ExactResources.sumOne e.symm with ⟨l,rfl⟩ | ⟨h,_⟩
    · rw [addZero] at w
      rwa [← ExactResources.singleEq l,ExactResources.singleEq w]
    exact False.elim (ExactResources.singleNe a h)
  exact fun k => ⟨_,_,0,k,(addZero _).symm,(addZero _).symm⟩

theorem alone {x : A} {v} (k : many D p (single x) v) :
    ∃ y, D p x y ∧ v = single y := by
  obtain ⟨a,b,c,q,e,w⟩ := k
  rcases ExactResources.sumOne e.symm with ⟨l,rfl⟩ | ⟨h,_⟩
  · rw [addZero] at w
    exact ⟨_,(ExactResources.singleEq l) ▸ q,w⟩
  exact False.elim (ExactResources.singleNe a h)

theorem member {x : A} {u v k : Bag A} (h : u+v = single x+k) :
    (∃ l, u = single x+l ∧ k = l+v) ∨ ∃ l, v = single x+l ∧ k = u+l := by
  obtain ⟨a,rfl⟩ := listRep u
  obtain ⟨b,rfl⟩ := listRep v
  obtain ⟨c,rfl⟩ := listRep k
  rw [appendB,consB] at h
  have j := bagEq.mp h
  rcases List.mem_append.mp (j.mem_iff.mpr List.mem_cons_self) with l|l
  · obtain ⟨a,d,rfl⟩ := List.mem_iff_append.mp l
    have q : bag (a ++ x::d) = single x + bag (a++d) := bagEq.mpr List.perm_middle
    rw [← appendB,q,assoc,appendB,consB] at h
    exact .inl ⟨_,q,bagEq.mpr (bagEq.mp h.symm).cons_inv⟩
  obtain ⟨b,d,rfl⟩ := List.mem_iff_append.mp l
  have q : bag (b ++ x::d) = single x + bag (b++d) := bagEq.mpr List.perm_middle
  rw [← appendB,q,← assoc,comm _ (single x),assoc,appendB,consB] at h
  exact .inr ⟨_,q,bagEq.mpr (bagEq.mp h.symm).cons_inv⟩

theorem sums (D : Edit A) : Sums (many D) := by
  constructor
  · rintro p r ⟨a,b,k,_,e,_⟩
    exact ExactResources.singleNe _ (ExactResources.sumZero e.symm).1
  intro p u v t
  constructor
  · rintro ⟨x,y,k,b,e,rfl⟩
    rcases member e with ⟨l,rfl,rfl⟩ | ⟨l,rfl,rfl⟩
    · exact .inl ⟨_,⟨_,_,_,b,rfl,rfl⟩,(assoc _ _ _).symm⟩
    exact .inr ⟨_,⟨_,_,_,b,rfl,rfl⟩,by rw [← assoc,comm (single y) u,assoc]⟩
  rintro (⟨_,⟨x,y,k,h,rfl,rfl⟩,rfl⟩|⟨_,⟨x,y,k,h,rfl,rfl⟩,rfl⟩)
  · exact ⟨_,_,_,h,assoc _ _ _,assoc _ _ _⟩
  exact ⟨_,_,u+k,h,by rw [← assoc,comm u (single x),assoc],by rw [← assoc,comm u (single y),assoc]⟩

theorem forkSums [Cost R] [Cost S] {U : Edit R} {V : Edit S} (h : Sums U) (k : Sums V) :
    Sums (fork U V) := by
  constructor
  · rintro _ _ (⟨q,_⟩|⟨_,q⟩)
    · exact h.zero q
    exact k.zero q
  rintro p ⟨a,b⟩ ⟨c,d⟩ ⟨x,y⟩
  change ((U p (a+c) x ∧ b+d = y) ∨ (a+c = x ∧ V p (b+d) y)) ↔ _
  rw [h.plus,k.plus]
  constructor
  · rintro (⟨(⟨u,r,rfl⟩|⟨u,r,rfl⟩),rfl⟩|⟨rfl,(⟨v,r,rfl⟩|⟨v,r,rfl⟩)⟩)
    · exact .inl ⟨(u,b),.inl ⟨r,rfl⟩,rfl⟩
    · exact .inr ⟨(u,d),.inl ⟨r,rfl⟩,rfl⟩
    · exact .inl ⟨(a,v),.inr ⟨rfl,r⟩,rfl⟩
    exact .inr ⟨(c,v),.inr ⟨rfl,r⟩,rfl⟩
  rintro (⟨⟨u,v⟩,q,e⟩|⟨⟨u,v⟩,q,e⟩)
  · change (x,y) = (u+c,v+d) at e
    cases e
    rcases q with ⟨r,l⟩|⟨l,r⟩
    · exact .inl ⟨.inl ⟨_,r,rfl⟩,congrArg (· + d) l⟩
    exact .inr ⟨congrArg (· + c) l,.inl ⟨_,r,rfl⟩⟩
  change (x,y) = (a+u,b+v) at e
  cases e
  rcases q with ⟨r,l⟩|⟨l,r⟩
  · exact .inl ⟨.inr ⟨_,r,rfl⟩,congrArg (b + ·) l⟩
  exact .inr ⟨congrArg (a + ·) l,.inr ⟨_,r,rfl⟩⟩

end F17.MarkerChanges
