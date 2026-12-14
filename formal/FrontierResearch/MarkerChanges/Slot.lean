import FrontierResearch.MarkerChanges.Supply

/-! In an abstraction the last input resource becomes a
demand, which reverses the sign of a change at that slot. -/
namespace F17.MarkerChanges
open ExactResources (Web Slot Bag bag single listRep Value Env tag val raw table trace
  noneV nothing empty supply zeroSupply oneSupply addSupply gather Cost consB bagEq appendB)
open ExactResources.Cost
open TraceRelabeling (Node forest leaf ask skip require)
open SwappedModels (front add)

variable {A B C R S : Type} {p : Bool}

variable {D : Edit A} {E : Edit B} {F : Edit C}
  {f : A → B → Prop} {g : B → C → Prop}

variable [Cost R] {H : Edit R} {x : Value A R}

structure Opens (s : Slot A B) (D : Edit A) (E : Edit B) : Prop where
  edit : ∀ {p l k u v}, E p (s.code l u) (s.code k v) ↔
    (l = k ∧ E p u v) ∨ (many D (!p) l k ∧ u = v)

variable {s : Slot A B} {b : Value B (R × Bag A)}

open ExactResources (absV unroll liftV fresh coin)

theorem Opens.atCode (w : Opens s D E) {x u k}
    (v : s.arg x = k ∧ E p (s.result x) u ∨ many D (!p) (s.arg x) k ∧ s.result x = u) :
    E p x (s.code k u) := by
  have h := w.edit.mpr v
  rwa [s.eta] at h

omit [Cost R] in
theorem intoSlot (w : Opens s D E) (i : Live E (fork H (many D)) b) :
    Live E H (absV s b) := by
  constructor
  · intro p x y u a e
    have v := w.edit (l:=s.arg x) (k:=s.arg u) (u:=s.result x) (v:=s.result u) (p:=p)
    rw [s.eta,s.eta] at v
    rcases v.mp e with ⟨k,r⟩|⟨k,r⟩
    · rcases i.left a r with ⟨⟨z,l⟩,⟨h,g⟩|⟨h,g⟩,d⟩|⟨t,h,d⟩
      · exact .inl ⟨z,h,by unfold absV;rw [← k,show s.arg x = l from g];exact d⟩
      · refine .inr ⟨s.code l (s.result u),?_,(unroll _ _ _ _ _).mpr ?_⟩
        · exact w.atCode (.inr ⟨by rw [Bool.not_not,← k];exact g,rfl⟩)
        exact (show y = z from h).symm ▸ d
      refine .inr ⟨s.code (s.arg u) t,?_,(unroll _ _ _ _ _).mpr (by rw [← k];exact d)⟩
      exact w.atCode (.inl ⟨rfl,h⟩)
    have j : fork H (many D) (!p) (y,s.arg x) (y,s.arg u) := .inr ⟨rfl,k⟩
    rcases i.right a j with ⟨z,h,d⟩|⟨⟨z,l⟩,⟨h,g⟩|⟨h,g⟩,d⟩
    · refine .inr ⟨s.code (s.arg u) z,?_,(unroll _ _ _ _ _).mpr d⟩
      exact w.atCode (.inl ⟨rfl,r ▸ h⟩)
    · rw [Bool.not_not] at h
      exact .inl ⟨z,h,by unfold absV;rw [← r,show s.arg u = l from g];exact d⟩
    refine .inr ⟨s.code l (s.result u),?_,(unroll _ _ _ _ _).mpr ?_⟩
    · exact w.atCode (.inr ⟨g,rfl⟩)
    rw [← r,show y = z from h];exact d
  intro p y x z a e
  have j : fork H (many D) p (y,s.arg x) (z,s.arg x) := .inl ⟨e,rfl⟩
  rcases i.right a j with ⟨u,h,d⟩|⟨⟨v,l⟩,⟨h,g⟩|⟨h,g⟩,d⟩
  · refine .inl ⟨s.code (s.arg x) u,?_,(unroll _ _ _ _ _).mpr d⟩
    exact w.atCode (.inl ⟨rfl,h⟩)
  · exact .inr ⟨v,h,by unfold rev absV;rw [show s.arg x = l from g];exact d⟩
  refine .inl ⟨s.code l (s.result x),?_,(unroll _ _ _ _ _).mpr ?_⟩
  · exact w.atCode (.inr ⟨g,rfl⟩)
  rw [show z = v from h];exact d


theorem Opens.see (w : Opens s D E) {x u k} (v : E p (s.code k u) x) :
    (∃ z, E p u z ∧ x = s.code k z) ∨ ∃ l, many D (!p) k l ∧ x = s.code l u := by
  rw [← s.eta x,w.edit] at v
  rcases v with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨_,b,by rw [a,s.eta]⟩
  exact .inr ⟨_,a,by rw [b,s.eta]⟩

def expose (s : Slot A B) (x : Value B R) : Value B (R × Bag A) :=
  fun z r => x (s.code r.2 z) r.1

omit [Cost R] in
theorem outSlot (w : Opens s D E) {y : Value B R} (i : Live E H y) :
    Live E (fork H (many D)) (expose s y) := by
  constructor
  · rintro p z ⟨r,l⟩ u a e
    have k : E p (s.code l z) (s.code l u) := w.edit.mpr (.inl ⟨rfl,e⟩)
    rcases i.left a k with ⟨t,c,d⟩|⟨t,c,d⟩
    · exact .inl ⟨(t,l),.inl ⟨c,rfl⟩,d⟩
    rcases w.see c with ⟨v,h,rfl⟩|⟨v,h,rfl⟩
    · exact .inr ⟨_,h,d⟩
    rw [Bool.not_not] at h
    exact .inl ⟨(r,v),.inr ⟨rfl,h⟩,d⟩
  rintro p ⟨r,l⟩ z ⟨t,k⟩ a e
  change (H p r t ∧ l = k ∨ r = t ∧ many D p l k) at e
  rcases e with ⟨b,rfl⟩|⟨rfl,b⟩
  · rcases i.right a b with ⟨v,h,d⟩|⟨v,h,d⟩
    · rcases w.see h with ⟨u,c,rfl⟩|⟨u,c,rfl⟩
      · exact .inl ⟨_,c,d⟩
      exact .inr ⟨(t,u),.inr ⟨rfl,c⟩,d⟩
    exact .inr ⟨(v,l),.inl ⟨h,rfl⟩,d⟩
  have c : E (!p) (s.code l z) (s.code k z) :=
    w.edit.mpr (.inr ⟨by rwa [Bool.not_not],rfl⟩)
  rcases i.left a c with ⟨v,h,d⟩|⟨v,h,d⟩
  · exact .inr ⟨(v,k),.inl ⟨h,rfl⟩,d⟩
  rw [Bool.not_not] at h
  rcases w.see h with ⟨u,i,rfl⟩|⟨u,i,rfl⟩
  · exact .inl ⟨_,i,d⟩
  exact .inr ⟨(r,u),.inr ⟨rfl,i⟩,d⟩

theorem introduce (D : Edit A) (h : Sums H) : Live D (fork H (many D)) (fresh A R) := by
  constructor
  · rintro p u _ v rfl g
    exact .inl ⟨(0,single v),.inr ⟨rfl,one.mpr g⟩,rfl⟩
  rintro p _ u ⟨r,l⟩ rfl a
  change (H p 0 r ∧ _ ∨ (0:R) = r ∧ many D p (single u) l) at a
  rcases a with ⟨v,_⟩|⟨rfl,q⟩
  · exact False.elim (h.zero v)
  obtain ⟨_,g,rfl⟩ := alone q
  exact .inl ⟨_,g,rfl⟩

omit [Cost R] in
theorem raise (E : Edit B) (k : Live D H x) : Live D (fork H (many E)) (liftV B x) := by
  constructor
  · rintro p u ⟨r,l⟩ v ⟨a,c⟩ b
    rcases k.left a b with ⟨t,w,d⟩|⟨t,w,d⟩
    · exact .inl ⟨(t,l),.inl ⟨w,rfl⟩,d,c⟩
    exact .inr ⟨_,w,d,c⟩
  rintro p ⟨r,l⟩ u ⟨t,g⟩ ⟨a,c⟩ (⟨b,d⟩|⟨_,b⟩)
  · rcases k.right a b with ⟨v,w,y⟩|⟨v,w,y⟩
    · exact .inl ⟨_,w,y,d.symm.trans c⟩
    exact .inr ⟨(v,g),.inl ⟨w,rfl⟩,y,d.symm.trans c⟩
  exact False.elim ((sums E).zero (c ▸ b : many E p 0 g))

end F17.MarkerChanges
