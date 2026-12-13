import FrontierResearch.OffSpine.ArityLaw
import FrontierResearch.OffSpine.Majority

/-! The first mixed positive spine defeats the one-coordinate mask
with constant-size exceptions, at every positive support capacity. -/
namespace F17.OffSpine.Arity.Mixed
open Pure.Model Arrays Transfer
open Diagonal (code key hit vv)
open Tags (ap absD bot cb cp closedAbs eval constFin)
open Tags.Boundary (finId)
open Branching (pick pickSound paintClosed)
open Ty (var arr)

def type := arr (var 0) (S (var 0))

def action (j : Rows.Slot) (x t : D) : D := fun u =>
  (t (key N) ∧ x u) ∨ ∃ a, a ≠ N ∧ t (key a) ∧ Rows.paint (arr a vv) j u

def gate (j : Rows.Slot) := absD fun x => absD fun t => absD fun _ => action j x t
def row : Row := fun j => gate j.2

theorem actionFin (j) {x t} (h : Tags.Fin x) (g : Tags.Fin t) :
    Tags.Fin (fun z => action j (x z) (t z)) := by
  intro z u
  apply eitherFin (both (g z _) (h z _))
  rintro ⟨a,v,e,l⟩
  obtain ⟨s,b,w⟩ := g z _ e
  exact ⟨s,b,fun _ p => ⟨a,v,w _ p,l⟩⟩

theorem inner (j x) : Tags.Fin (fun t => absD fun _ => action j x t) :=
  fun z u => actionFin j (constFin x) finId z (cod u)
theorem outer (j) : Tags.Fin (fun x => absD fun t => absD fun _ => action j x t) :=
  fun z u => actionFin j finId (constFin (hull (dom u))) z (cod (cod u))
theorem goodRow : good row := by
  intro j
  apply closedAbs (outer j.2)
  intro x c
  apply closedAbs (inner j.2 x)
  intro t _
  apply closedAbs (constFin _)
  intro _ _ _ _ e v
  rcases v with ⟨h,g⟩|⟨a,h,g,p⟩
  · exact .inl ⟨h,c e g⟩
  exact .inr ⟨a,h,g,paintClosed a j.2 e p⟩

theorem atCode (j a) {x z} (h : Closed x) (g : Closed z) :
    ap (ap (ap (gate j) x) (code a)) z =
      if a = N then x else Rows.paint (arr a vv) j := by
  rw [gate,eval (outer _) h,eval (inner _ _) (show Closed (code a) from cp _),
    eval (constFin _) g]
  funext u
  apply propext
  split
  · subst a
    exact ⟨fun v => v.elim And.right (fun ⟨_,w,e,_⟩ => False.elim (w ((hit _ _).mp e).symm)),
      fun v => .inl ⟨Ent.refl,v⟩⟩
  next w =>
    refine ⟨?_,fun v => .inr ⟨a,w,Ent.refl,v⟩⟩
    rintro (⟨e,_⟩|⟨b,_,e,p⟩)
    · exact False.elim (w ((hit _ _).mp e))
    have r := (hit _ _).mp e
    subst b; exact p

theorem paintPass (d n) (t : Letters) :
    (cap d).holds n (fun j => Rows.paint (arr (t j.1) vv) j.2) := by
  refine ⟨always (fun m => ⟨Rows.low (x := Rows.paint (arr (t m) vv)) (.inr ⟨_,rfl⟩),?_⟩),
    always ?_⟩
  · intro i v
    have p := (hit (arr (t m) vv) i).mp v
    subst i
    change Rows.paint (arr (t m) vv) (some (arr (t m) vv)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro m
    refine ⟨[arr (t m) vv],by simp [count],?_⟩
    intro j v
    exact Classical.byContradiction fun h => v (by
      have ne : j ≠ arr (t m) vv := by simpa using h
      simp [Rows.paint,ne])

theorem ordinary (d W σ n) :
    holds W type (extendAt 0 (cap d) σ) n row := by
  intro r _ x c h m _ a _ q _ l _ z b _
  have e : act (act (act row x) (markTag a)) z =
      fun j => if a j.1 = N then x j else Rows.paint (arr (a j.1) vv) j.2 :=
    funext fun j => atCode _ _ (c j) (b j)
  rw [e]
  change (cap d).holds r x at h
  change (cap d).holds l _
  have u := paintPass d l a
  constructor
  · apply (h.1.and u.1).imp
    intro m v
    by_cases e : a m = N
    · simpa only [e,if_true] using v.1
    · simpa only [if_neg e] using v.2
  · apply (h.2.and u.2).imp
    intro m v
    by_cases e : a m = N
    · simpa only [e,if_true] using v.1
    · simpa only [if_neg e] using v.2

theorem safePick (d n k) : Safe d (cap d) n (pick k) := by
  have v : Sparse.Live (cap d) n (pick k) :=
    fun m _ _ l _ _ => paintPass d m (fun j => l j k)
  exact ⟨v,fun _ => ⟨pick k,fun _ _ _ _ => paintClosed _ _,fun _ _ {_} _ => constFin _,
    fun _ => ⟨k,fun _ _ _ _ h => by unfold pick; rw [h]⟩,
    ⟨start,always fun _ _ _ _ _ _ => Rows.same _⟩,v⟩⟩

def out := app (app (app (lift row) (pick 0)) (tag (letter 1))) zero

theorem fails (d n) : ¬Safe d (cap d) n out := by
  rintro ⟨_,f⟩
  obtain ⟨x,h⟩ := f rfl
  let e : Inputs := fun _ => Stream.Raw.empty
  let l : Table := fun _ _ => N
  have u : Sparse.EnvOK (cap d) n e := by
    refine ⟨fun _ => Stream.Raw.valid,?_⟩
    intro k t _ z _
    change (cap d).holds n (act (act (diag bot) (markTag t)) z)
    rw [actBot,actBot]; exact (cap d).base _
  obtain ⟨s,g⟩ := limit (h.ok n (stay _) e l u (fun j _ => (allTags N _ legalN).1 j)).2
  obtain ⟨t,p⟩ := h.upper
  obtain ⟨r,a⟩ := g.and p
  let b := join s t
  obtain ⟨c,w⟩ := b.cost
  let m := r+c
  have v := a m (by unfold m; omega)
  obtain ⟨k,y⟩ := h.letter m
  have sub : (keys m).map (fun z => arr z vv) ⊆ b.sets m := by
    intro i f
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp f
    apply Classical.byContradiction
    intro o
    have o1 : arr z vv ∉ s.sets m := fun q => o (List.mem_append_left _ q)
    have o2 : arr z vv ∉ t.sets m := fun q => o (List.mem_append_right _ q)
    let j := if k = 0 then 1 else 0
    let l' := put (l m) j z
    have ne : k ≠ j := by unfold j; split <;> omega
    apply v.1 _ o1 .ground
    unfold Transfer.run
    rw [y _ _ _ l' (by simp [l',put,ne])]
    apply v.2 _ o2 _ _ Stream.Raw.valid
    change ap (ap (ap (gate (some (arr z vv))) (Rows.paint (arr (l' 0) vv) _))
      (code (l' 1))) bot _
    rw [atCode _ _ (paintClosed _ _) cb]
    by_cases hk : k = 0
    · by_cases hz : z = N
      · subst z; simp [l',j,hk,put,l,Rows.paint]; exact Ent.refl
      · simp [l',j,hk,put,l,hz,Rows.paint]; exact Ent.refl
    · simp [l',j,hk,put,l,Rows.paint]; exact Ent.refl
  have nd : ((keys m).map (fun z => arr z vv)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun {x y} ne z => ne (Ty.arr.inj z).1) (Pairs.distinct m)
  have len := Nat.le_trans (nd.length_le_of_subset sub) (w m)
  simp [keys,Probes.size] at len
  unfold m at len; omega

theorem noLift (d y i σ n) :
    ¬rel (tests d y i) type (ext 0 (Answer d (cap d)) σ) (some (cap d)) n (lift row) :=
  fun h => fails d n (h _ (here _) _ (stay _) _ (pickSound _ _) (safePick _ _ _)
    _ (here _) _ (stay _) _ _ (project _ _ _ _) _ (here _) _ (stay _) _
    (zeroSound _) trivial)

end F17.OffSpine.Arity.Mixed
