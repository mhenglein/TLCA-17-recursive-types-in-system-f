import FrontierResearch.ExactResources.Programs

/-! Exactly one request in the decoder bag can account for one
marked observation. All remaining occurrences have cost zero. -/
namespace F17.ExactResources
open Cost
open SwappedModels (add front next head tail)

variable {A B R S : Type} [Cost R] [Cost S]


theorem distinguish {x : Value B (Bag A)} {p l} (v : supply x l (single p)) :
    ∃ q k, l = single q + k ∧ x q (single p) ∧ supply x k 0 := by
  obtain ⟨l,rfl⟩ := listRep l
  induction l with
  | nil => exact False.elim (singleNe _ (show single p = 0 from v))
  | cons q l h =>
    rw [← consB,addSupply] at v
    obtain ⟨i,j,g,t,e⟩ := v
    rw [oneSupply] at g
    rcases sumOne e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨q,bag l,rfl,g,t⟩
    obtain ⟨r,k,s,b,a⟩ := h t
    refine ⟨r,single q+k,?_,b,(addSupply _ _ _ _).mpr
      ⟨0,0,(oneSupply _ _ _).mpr g,a,addZero _⟩⟩
    rw [← consB,s,← assoc,comm (single q),assoc]

theorem suppliesZero {x : Value B (Bag A)} {P : Pred B} {l}
    (a : ∀ q, x q 0 → P q) (u : supply x l 0) : fits P l := by
  obtain ⟨l,rfl⟩ := listRep l
  rw [fitsAt]
  induction l with
  | nil => simp
  | cons q l ih =>
    obtain ⟨i,j,g,t,e⟩ := (show gather x (q::l) 0 from u)
    obtain ⟨rfl,rfl⟩ := sumZero e
    exact List.forall_mem_cons.mpr ⟨a _ g,ih t⟩

variable {w : Web} {s t : Ty} {e d : Tm}

def trace (w : Web) (e d : Tm) (p q : w.D) :=
  table w e q (single p) ∧
    ∃ k, table w d p (single q + k) ∧ supply (table w e) k 0

theorem existsTrace (w : Web) (l : Embeds 0 s t e d) (p) :
    ∃ q, trace w e d p q := by
  have h : step w d (table w e) p (single p) := by rw [law w l];rfl
  obtain ⟨m,i,j,b,z,g⟩ := h
  rw [zeroCost w b,zeroAdd] at g
  subst j
  obtain ⟨q,k,rfl,v,a⟩ := distinguish z
  rw [zeroCost w b] at b
  exact ⟨q,v,k,b,a⟩

theorem costOnly (l : Embeds 0 s t e d) {p q} (u : trace w e d p q) (r) :
    table w e q r ↔ r = single p := by
  constructor
  · intro h
    obtain ⟨k,b,z⟩ := u.2
    have a : step w d (table w e) p r := ⟨_,0,r,b,(addSupply _ _ _ _).mpr
      ⟨r,0,(oneSupply _ _ _).mpr h,z,addZero _⟩,zeroAdd _⟩
    rw [law w l] at a
    exact a
  rintro rfl
  exact u.1

theorem exactAt (l : Embeds 0 s t e d) {p q} (u : trace w e d p q)
    (x : Value w.D (Bag w.D)) (r) : step w e x q r ↔ x p r := by
  constructor
  · rintro ⟨k,i,j,b,a,g⟩
    have z0 := zeroCost w b
    subst i
    have z := (costOnly l u k).mp b
    subst k
    rw [zeroAdd] at g
    subst j
    exact (oneSupply _ _ _).mp a
  intro h
  exact ⟨_,0,r,u.1,(oneSupply _ _ _).mpr h,zeroAdd _⟩

theorem admits (l : Embeds 0 s t e d) {p q} (u : trace w e d p q) (m : Policy w) :
    interp m s (init w) p ↔ interp m t (init w) q := by
  constructor
  · exact fun h => transfer w l.code m u.1 ((fitsOne _ _).mpr h)
  intro h
  obtain ⟨k,b,z⟩ := u.2
  apply transfer w l.decode m b
  have y : fits (interp m t (init w)) k :=
    suppliesZero (fun _ g => transfer w l.code m g (fitsEmpty _)) z
  exact (addSupply _ _ _ _).mpr ⟨0,0,(fitsOne _ _).mpr h,y,rfl⟩

theorem inject {f : w.D → w.D} (l : Embeds 0 s t e d)
    (v : ∀ p, trace w e d p (f p)) : Function.Injective f := by
  intro i j h
  have a := v i
  rw [h] at a
  exact singleEq ((costOnly l (v j) _).mp a.1)

theorem embedding (w : Web) (l : Embeds 0 s t e d) :
    ∃ f : w.D → w.D, Function.Injective f ∧ ∀ p, trace w e d p (f p) ∧
      (∀ r, table w e (f p) r ↔ r = single p) ∧
      (∀ x r, step w e x (f p) r ↔ x p r) ∧
      (∀ m : Policy w, interp m s (init w) p ↔ interp m t (init w) (f p)) := by
  let f p := Classical.choose (existsTrace w l p)
  have a p : trace w e d p (f p) := Classical.choose_spec (existsTrace w l p)
  exact ⟨f,inject l a,fun p => ⟨a p,costOnly l (a p),exactAt l (a p),admits l (a p)⟩⟩

end F17.ExactResources
