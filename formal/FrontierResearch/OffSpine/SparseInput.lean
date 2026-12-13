import FrontierResearch.OffSpine.SparseProbe

/-! H₀ still lifts. The comparison at a domain hull is only needed
at good auxiliary slots, uniformly over all closed arguments. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Tags (ap absD cb cp bot closedAp closedAbs eval finAp constFin)
open Rows (Below same apBelow)
open Ty (var)

/-- At the base use only ordinary constant tags other than the chosen
private tag. At a query, expose the chosen tag only at its answer predicate.
Fresh letter projections use the unrestricted candidate. -/
def tests (y : Row) (i : Ty) : Rule
  | none, t, p => ∃ a, t = const a ∧ a ≠ i ∧ big y (fixed a) (down p)
  | some q, t, p =>
      (∃ a, t = const a ∧ a ≠ i ∧ validTag (fixed a)) ∨
      (t = const i ∧ p = Answer q ∧ big y (fixed i) q ∧ q ≠ top) ∨
      (∃ k, t = letter k ∧ p = allP)

theorem project (y i q k) : tests y i (some q) (letter k) allP :=
  .inr (.inr ⟨k,rfl,rfl⟩)

theorem carry {y i w v t p} (r : reach w v) (h : tests y i w t p) :
    tests y i v t p := by
  rcases r with e|rfl
  · subst w
    cases v with
    | none => exact h
    | some q =>
      obtain ⟨a,b,c,d⟩ := h
      exact .inl ⟨a,b,c,d.1⟩
  exact h

theorem symb {y i q t p} (h : tests y i (some q) t p) :
    (∀ l : Table, Legal l → validTag (fun m => t (l m))) ∧
    (∃ k : Nat, ∀ l r, l k = r k → t l = t r) := by
  rcases h with ⟨a,rfl,_,b⟩|⟨rfl,_,g,_⟩|⟨k,rfl,_⟩
  · exact ⟨fun _ _ => b,0,fun _ _ _ => rfl⟩
  · exact ⟨fun _ _ => g.1,0,fun _ _ _ => rfl⟩
  exact ⟨fun _ b m => b m k,k,fun _ _ e => e⟩


variable {q : Can} {y : Row} {i : Ty} {n : Stage}
theorem projectS (k n σ) : rel (tests y i) (S (var 0)) (ext 0 (Answer q) σ)
    (some q) n (arg k) := by
  intro r e m _ t p v s f l _ x c _
  subst_vars
  have er := leaf e
  subst r
  have es := leaf f
  subst s
  obtain ⟨w,j,d⟩ := symb v
  let u : F := fun _ b a => ap (ap (b k) (Diagonal.code (t a))) Fibre.hi
  change Safe q l _
  refine ⟨?_,?_⟩
  · intro z _ b a g o
    have eq : Transfer.run (app (app (arg k) (tag t)) x) b a =
        act (act (fun j => b j k) (markTag (fun m => t (a m)))) (Transfer.run x b a) := by
      funext j; unfold Transfer.run app arg; rw [cleanEq (g.1 j k)]; rfl
    rw [eq]; exact g.2 k _ (w a o) (Transfer.run x b a) (fun j => c.1 j _ _)
  intro eq; subst q
  refine ⟨u,?_,?_,fun _ => ⟨j,?_⟩,⟨start,always ?_⟩,?_⟩
  · exact fun _ _ _ h => closedAp (closedAp (h k) _) _
  · exact fun _ _ _ h => finAp (finAp (h k) (constFin _)) (constFin _)
  · intro j' b a a' h; unfold u; rw [d a a' h]
  · intro m i _ b a v
    unfold app arg; rw [cleanEq (v k)]
    exact apBelow (same _) (fun t _ => Square.greatest t)
  exact fun _ _ b a g o => g.2 k _ (w a o) (diag Fibre.hi) (fun _ => cp _)

theorem instS {σ s} (p : holds (big y) (S (var 0)) (extendAt 0 q σ) n s) :
    Lookup q n s := by
  intro t o x c
  exact p n (stay _) t o top (total y t o)
    n (stay _) x c trivial

theorem functionPass {σ g} (k) (a : Uses k g) (b : Live q n (app g (arg k)))
    (e l) (u : EnvOK q n e) (w : Legal l) :
    holds (big y) (Ty.arr (S (var 0)) (var 0)) (extendAt 0 q σ) n (Transfer.run g e l) := by
  intro m d x c p
  let r := fun j => put (e j) k (x j)
  have eq : Transfer.run (app g (arg k)) r l = act (Transfer.run g e l) x := by
    funext j
    change ap (g j (put (e j) k (x j)) _) (clean (put (e j) k (x j) k)) = _
    rw [a _ _ _ _ _ (before _) (fun _ _ => rfl)]
    simp only [put,if_true,cleanEq (c j)]; rfl
  rw [← eq]
  apply b _ d _ _ _ w
  refine ⟨fun j => validPut k (u.1 j) (c j),?_⟩
  intro i
  by_cases h : i = k
  · simp only [r,put,h,if_true]; exact instS p
  simp only [r,put,if_neg h]
  exact fun t v z g => q.later d (u.2 i t v z g)

theorem bindPass {σ x} (k) (f : smooth x) (b : Live q n x)
    (e l) (u : EnvOK q n e) (w : Legal l) :
    holds (big y) (Ty.arr (S (var 0)) (var 0)) (extendAt 0 q σ) n (Transfer.run (bind k x) e l) := by
  intro m d s c p
  let r := fun j => put (e j) k (s j)
  have eq : act (Transfer.run (bind k x) e l) s = Transfer.run x r l :=
    funext fun j => eval (bindFin f k j (e j) _) (c j)
  rw [eq]
  apply b _ d _ _ _ w
  refine ⟨fun j => validPut k (u.1 j) (c j),?_⟩
  intro i
  by_cases h : i = k
  · simp only [r,put,h,if_true]; exact instS p
  simp only [r,put,if_neg h]
  exact fun t v z g => q.later d (u.2 i t v z g)


theorem abstractMajor {g x k} (cg : closed g) (a : Uses k g) (v : Major (app g (arg k)) x) :
    Major g (bind k x) := by
  obtain ⟨b,h⟩ := v
  refine ⟨b,h.imp ?_⟩
  intro m u i d e l c t z
  have o := u i d (put e k (hull (dom t))) l (validPut k c (closedHull _))
  unfold app arg at o
  rw [a _ _ _ _ _ (before _) (fun _ _ => rfl)] at o
  simp only [put,if_true,cleanEq (closedHull _)] at o
  have j : absD (ap (g (m,some i) e l)) t := by rw [Tags.eta (cg _ e l c)]; exact z
  exact o (cod t) j

theorem liftH {σ h} (c : good h) (p : holds (big y) (H (var 0)) (extendAt 0 q σ) n h)
    (i τ) : rel (tests y i) (H (var 0)) (ext 0 (Answer q) τ) (some q) n (lift h) := by
  intro w r m d g cg v
  have e := leaf r; subst w
  obtain ⟨k,_,a⟩ := cg.2
  obtain ⟨u,tst⟩ := (show Safe q m (app g (arg k)) from
    v _ (here _) _ (stay _) _ (argSound k q) (projectS k _ _))
  change Safe q m _
  refine ⟨?_,?_⟩
  · intro l f b t l1 l2
    have j := functionPass (σ := σ) (y := y) k a (n := l)
      (fun _ h => u _ (move f h)) b t l1 l2
    exact p l (move d f) _ (fun j => cg.1 j _ _) j
  intro eq; subst q
  obtain ⟨x,z⟩ := tst rfl
  refine ⟨app (lift h) (bind k x),?_,?_,?_,?_,?_⟩
  · exact fun _ _ _ _ => closedAp (c _) _
  · exact fun _ _ _ b => finAp (constFin _) (bindSmooth z.fin k _ _ b)
  · intro b
    obtain ⟨i,o⟩ := z.letter b
    exact ⟨i,fun _ _ _ _ h => congrArg (ap _) (congrArg absD
      (funext fun _ => o _ _ _ _ h))⟩
  · obtain ⟨b,hb⟩ := abstractMajor (fun j e l _ => cg.1 j e l) a z.upper
    exact ⟨b,hb.imp (fun _ w j r e l f => apBelow (same _) (w j r e l f))⟩
  intro l f b t l1 l2
  have j := bindPass (σ := σ) (y := y) k z.fin (n := l)
    (fun _ h => z.ok _ (move f h)) b t l1 l2
  exact p l (move d f) _ (fun j => bindClosed z.fin z.cl k j _ _ (l1.1 j)) j

end F17.OffSpine.Sparse
