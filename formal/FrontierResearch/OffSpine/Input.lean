import FrontierResearch.OffSpine.Tests

namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Tags (bot cb cp ap absD closedAp closedAbs constFin eval finAp)
open Rows (Below apBelow same)
open Pairs (big)
open Ty (var)

def put {α : Type} (r : Nat → α) (k : Nat) (a : α) : Nat → α :=
  fun i => if i = k then a else r i

theorem before {α r k} (a : α) : sameTo k (put r k a) r :=
  fun _ h => if_neg (Nat.ne_of_lt h)
theorem validPut {e x} (k) (v : Valid e) (c : Closed x) : Valid (put e k x) := by
  intro i; unfold put; split
  · exact c
  exact v _
theorem famPut {f x} (k) (v : Tags.Family f) (c : Tags.Fin x) :
    Tags.Family (fun a => put (f a) k (x a)) := by
  intro i
  by_cases h : i = k
  · simp only [put,h,if_true]; exact c
  simp only [put,if_neg h]; exact v _

variable {q : Can} {y : Row} {i : Ty} {n : Stage}
/- Arbitrary raw environments occur in equalities of functions. Only
the actual projection must be closed there. Bounds use the raw variable. -/
open Classical in
noncomputable def clean (x : D) := if Closed x then x else bot
theorem cleanEq {x} (h : Closed x) : clean x = x := by simp [clean,h]
theorem cleanClosed (x) : Closed (clean x) := by
  unfold clean; split
  · assumption
  exact cb
noncomputable def arg (k : Nat) : F := fun _ e _ => clean (e k)
theorem argSound (k q) : sound (some q) (arg k) :=
  ⟨fun _ _ _ => cleanClosed _,k+1,by simp,fun _ _ _ _ _ h _ => congrArg clean (h k (Nat.lt_succ_self k))⟩

theorem argPass (k n σ) : rel (policy y i) (S (var 0)) (ext 0 (B q) σ)
    (some q) n (arg k) := by
  intro r e m _ t p v s f l _ x c _
  subst_vars
  have er := leaf e
  subst r
  have es := leaf f
  subst s
  obtain ⟨w,j,d⟩ := symb v
  let u : F := fun _ b a => ap (ap (b k) (Diagonal.code (t a))) Fibre.hi
  change safe q l _
  refine ⟨?_,u,?_,?_,⟨j,?_⟩,?_,?_⟩
  · intro z _ b a g o
    have eq : run (app (app (arg k) (tag t)) x) b a =
        act (act (fun j => b j k) (markTag (fun m => t (a m)))) (run x b a) := by
      funext j; unfold run app arg; rw [cleanEq (g.1 j k)]; rfl
    rw [eq]; exact g.2 k _ (w a o) (run x b a) (fun j => c.1 j _ _)
  · exact fun _ _ _ h => closedAp (closedAp (h k) _) _
  · exact fun _ _ _ h => finAp (finAp (h k) (constFin _)) (constFin _)
  · intro j' b a a' h; unfold u; rw [d a a' h]
  · intro j' b a v
    unfold app arg; rw [cleanEq (v k)]
    exact apBelow (same _) (fun t _ => Square.greatest t)
  exact fun _ _ b a g o => g.2 k _ (w a o) (diag Fibre.hi) (fun _ => cp _)

def bind (k : Nat) (x : F) : F :=
  fun j e l => absD (fun a => x j (put e k a) l)
theorem bindFin {x} (f : smooth x) (k j e l) :
    Tags.Fin (fun a => x j (put e k a) l) :=
  f _ _ (famPut k (Tags.fixed e) Tags.Boundary.finId)
theorem bindClosed {x} (f : smooth x) (c : closed x) (k) : closed (bind k x) :=
  fun j e l h => closedAbs (bindFin f k j e l) (fun _ g => c _ _ _ (validPut k h g))
theorem bindSmooth {x} (f : smooth x) (k) : smooth (bind k x) :=
  fun j l _ h a u => f j l (famPut k h (constFin (hull (dom u)))) a (cod u)

theorem instS {σ s} (p : holds (big y) (S (var 0)) (extendAt 0 q σ) n s) :
    lookup q n s := by
  intro t o x c
  exact p n (stay _) t (allTags N t o).1 top (Pairs.total y t o)
    n (stay _) x c trivial

theorem functionPass {σ g} (k) (a : Uses k g) (b : live q n (app g (arg k)))
    (e l) (u : envOK q n e) (w : tagsOK l) :
    holds (big y) (Ty.arr (S (var 0)) (var 0)) (extendAt 0 q σ) n (run g e l) := by
  intro m d x c p
  let r := fun j => put (e j) k (x j)
  have eq : run (app g (arg k)) r l = act (run g e l) x := by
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

theorem bindPass {σ x} (k) (f : smooth x) (b : live q n x)
    (e l) (u : envOK q n e) (w : tagsOK l) :
    holds (big y) (Ty.arr (S (var 0)) (var 0)) (extendAt 0 q σ) n (run (bind k x) e l) := by
  intro m d s c p
  let r := fun j => put (e j) k (s j)
  have eq : act (run (bind k x) e l) s = run x r l :=
    funext fun j => eval (bindFin f k j (e j) _) (c j)
  rw [eq]
  apply b _ d _ _ _ w
  refine ⟨fun j => validPut k (u.1 j) (c j),?_⟩
  intro i
  by_cases h : i = k
  · simp only [r,put,h,if_true]; exact instS p
  simp only [r,put,if_neg h]
  exact fun t v z g => q.later d (u.2 i t v z g)

/-- The bound must hold on every closed argument, even outside the
logical relation. Domain hulls at arbitrary tokens are closed. -/
theorem bindBound {g x k} (cg : closed g) (a : Uses k g) (v : below (app g (arg k)) x) :
    below g (bind k x) := by
  intro j e l c t u
  have o := v j (put e k (hull (dom t))) l (validPut k c (closedHull _))
  unfold app arg at o
  rw [a _ _ _ _ _ (before _) (fun _ _ => rfl)] at o
  simp only [put,if_true,cleanEq (closedHull _)] at o
  have m : absD (ap (g j e l)) t := by rw [Tags.eta (cg j e l c)]; exact u
  exact o (cod t) m

theorem liftH {σ h} (c : good h) (p : holds (big y) (H (var 0)) (extendAt 0 q σ) n h)
    (i τ) : rel (policy y i) (H (var 0)) (ext 0 (B q) τ) (some q) n (lift h) := by
  intro w r m d g cg v
  have e := leaf r; subst w
  obtain ⟨k,_,a⟩ := cg.2
  obtain ⟨u,x,z⟩ := (show safe q m (app g (arg k)) from
    v _ (here _) _ (stay _) _ (argSound k q) (argPass k _ _))
  change safe q m _
  refine ⟨?_,app (lift h) (bind k x),?_,?_,?_,?_,?_⟩
  · intro l f b t l1 l2
    have j := functionPass (σ := σ) (y := y) k a (n := l)
      (fun _ h => u _ (move f h)) b t l1 l2
    exact p l (move d f) _ (fun j => cg.1 j _ _) j
  · exact fun _ _ _ _ => closedAp (c _) _
  · exact fun _ _ _ b => finAp (constFin _) (bindSmooth z.fin k _ _ b)
  · obtain ⟨i,o⟩ := z.one
    exact ⟨i,fun _ _ _ _ h => congrArg (ap _) (congrArg absD
      (funext fun _ => o _ _ _ _ h))⟩
  · exact fun _ _ _ b => apBelow (same _) (bindBound (fun j a l _ => cg.1 j a l) a z.le _ _ _ b)
  intro l f b t l1 l2
  have j := bindPass (σ := σ) (y := y) k z.fin (n := l)
    (fun _ h => z.ok _ (move f h)) b t l1 l2
  exact p l (move d f) _ (fun j => bindClosed z.fin z.cl k j _ _ (l1.1 j)) j

end F17.OffSpine.Transfer
