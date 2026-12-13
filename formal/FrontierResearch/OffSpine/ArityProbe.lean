import FrontierResearch.OffSpine.ArityMask

/-! The selector and observation are unchanged. Only the type of
the ignored argument and the allowed private support change. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays
open Diagonal (code key hit vv other)
open Tags (ap cb cp bot finAp closedAp constFin eval)
open Tags.Boundary (finId)
open Ty (var arr)
open Sparse (P pair check run handler hc seen sees invoke selectAt cc)
open Pairs (readAt rc rf feed feedClosed supply supplyAt word)
open Rows (prefixPos)

def query (d : Nat) (x : Ty) := Ty.all (arr (H (var 0)) (arr (op (count d) (var 0))
    (arr (x.liftAt 0) (var 0))))
def handlerTy (d : Nat) (b : Ty) := Ty.all (arr (query d (var 0))
    (arr (arr (var 0) (b.liftAt 0)) (arr (var 0) (b.liftAt 0))))
def carrier (d : Nat) := Ty.all (arr (handlerTy d (var 0)) (var 0))

theorem binaryCase : carrier 0 = Branching.N2 := rfl
theorem ternaryCase : op (count 1) (var 0) =
    arr (var 0) (arr (var 0) (arr (var 0) (var 0))) := rfl

theorem opOK (n k i) : Ty.ok n (op k (var i)) ↔ i < n := by
  induction k <;> simp_all [op,Ty.ok]
theorem opBare (k i) : Diagonal.bare (op k (var i)) := by
  induction k <;> simp_all [op,Diagonal.bare,Ty.ok,opOK]

variable {W : Policy} {n : Stage} {i : Ty} {r₀ : Nat}

theorem selectPass {c} (o : validTag c) (t : W c top) (σ n) :
    holds W (query r₀ (var 0)) σ n (fun j => Sparse.select (c j.1)) := by
  intro m _ a _ q _ l _ h b g s us z cz _ r e x d _
  have u : act (act (act (act (fun j => Sparse.select (c j.1)) (markTag a)) h) z) x =
      act h (fun j => readAt (c j.1)) := funext fun j => selectAt _ _ (cz j) (b j) (d j)
  rw [u]
  apply g r (move us e) (fun j => readAt (c j.1)) (fun _ => rc _)
  intro p _ s cs hs
  have v : act (fun j => readAt (c j.1)) s = act (act s (markTag c)) (diag bot) :=
    funext fun j => eval (rf _) (cs j)
  rw [v]
  exact hs p (stay _) c o top t p (stay _) (diag bot) (fun _ => cb) trivial

theorem feedPass (a : Letters) (σ n) :
    holds W (H (var 0)) (extendAt 0 (cap r₀) σ) n (fun j => feed j.2 (code (a j.1))) := by
  intro r _ g c u
  have e : act (fun j => feed j.2 (code (a j.1))) g =
      act g (fun j => supply j.2 (code (a j.1))) :=
    funext fun j => eval (finAp finId (constFin _)) (c j)
  rw [e]
  apply u r (stay _) (fun j => supply j.2 (code (a j.1)))
    (fun j => Rows.packClosed _ (prefixPos _ _))
  intro m _ t _ _ _ l _ x h _
  let s : Letters := fun m => word (a m) (t m)
  have z : act (act (fun j => supply j.2 (code (a j.1))) (markTag t)) x =
      fun j => Rows.paint (s j.1) j.2 := funext fun j => supplyAt _ _ _ (h j)
  rw [z]
  change (cap r₀).holds l _
  refine ⟨always (fun m => ⟨Rows.low (x := Rows.paint (s m)) (.inr ⟨_,rfl⟩),?_⟩),always ?_⟩
  · intro i v
    have p := (hit (s m) i).mp v
    subst i
    change Rows.paint (s m) (some (s m)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro m
    refine ⟨[s m],by simp [count],?_⟩
    intro j v
    exact Classical.byContradiction fun h => v (by
      have ne : j ≠ s m := by simpa using h
      simp [Rows.paint,ne])

theorem handlerPass (o : i.ok 0) (g : W (fixed i) (cap r₀)) (n) :
    holds W (handlerTy r₀ (var 0)) (extendAt 0 (cap r₀) initial) n (fun j => Sparse.handler j.2 i) := by
  intro m _ a _ q _ r _ z c h l e u b _ s f x d _
  have t : act (act (act (act (fun j => Sparse.handler j.2 i) (markTag a)) z) u) x =
      act (act (act (act z (markTag (fixed i))) (fun j => feed j.2 (code (a j.1)))) (diag bot)) (diag bot) :=
    funext fun j => invoke _ _ _ (c j) (b j) (d j)
  rw [t]
  exact h s (move e f) (fixed i) (fun _ => o) (cap r₀) g s (stay _)
    _ (fun _ => feedClosed _ _) (feedPass a _ _) s (stay _) (diag bot) (fun _ => cb) (basic _ _ _ _) s (stay _) _ (fun _ => cb) (q.base _)

theorem unseen (o : i.ok 0) (g : W (fixed i) (cap r₀)) {x} (h : holds W (carrier r₀) initial n x) :
    Soon (fun m => ¬seen i (x (m,none))) := by
  have e := h n (stay _) (fixed i) (fun _ => o) (cap r₀) g n (stay _)
    (fun j => Sparse.handler j.2 i) (fun _ => hc _ _) (handlerPass o g _)
  exact (show (cap r₀).holds n _ from e).1.imp fun _ z => z.1
theorem fails (o : i.ok 0) (g : W (fixed i) (cap r₀)) (n) : ¬holds W (carrier r₀) initial n (Sparse.P i) := by
  intro h
  obtain ⟨m,y⟩ := unseen o g h
  exact y m (Nat.le_refl _) (sees i m)

theorem admit (tags : ∀ a : Letters, (∀ m, a m ∈ keys m) → W a top)
    (const : ∀ t q, W t q → q = top ∨ ∃ r, t = fixed r)
    (opts : ∀ q, W (fixed i) q → q = top ∨ ∃ b, Rate 1 b ∧ q = band b) (n) :
    holds W (carrier r₀) initial n (Sparse.P i) := by
  intro r _ t _ q v l _ f c h
  rcases const _ _ v with rfl|⟨a,rfl⟩
  · trivial
  have silent (m j) : act (act (Sparse.P i) (markTag (fixed a))) f (m,some j) = bot :=
    (congrArg (fun y => ap y (f (m,some j))) (Tags.apBot (code a))).trans (Tags.apBot _)
  have main (m) : act (act (Sparse.P i) (markTag (fixed a))) f (m,none) =
      check m i (code a) (f (m,none)) := run _ _ _ (c _)
  by_cases e : a = i
  · subst a
    rcases opts _ v with rfl|⟨b,y,rfl⟩
    · trivial
    obtain ⟨s,t,u,w,z⟩ := Pairs.miss (n := l) y
    have g := h l (stay _) s (allTags i _ u).1 top (tags _ u)
      l (stay _) (fun j => Sparse.select (t j.1)) (fun _ => cc _)
      (selectPass (r₀ := r₀) (allTags i _ w).1 (tags _ w) _ _)
      l (stay _) (diag bot) (fun _ => cb) (basic _ _ _ _)
      l (stay _) (diag bot) (fun _ => cb) trivial
    have offMain := (z.and (invisible (show (band b).holds l _ from g))).imp
      (fun m p => p.2 _ p.1)
    have zero : Soon (fun m => act (act (Sparse.P i) (markTag (fixed i))) f (m,none) = bot) := by
      apply offMain.imp
      intro m p
      rw [main]
      funext a; apply propext
      exact ⟨fun d => False.elim (p (d.2 _ (u m) _ (w m))),fun d => False.elim d⟩
    have lim (b) : limits b (act (act (Sparse.P i) (markTag (fixed i))) f) :=
      always (fun m j _ a => by rw [silent]; exact fun v => v)
    exact ⟨⟨zero.imp (fun m p => by rw [p]; exact ⟨fun v => v,fun _ v => False.elim v⟩),
      start,lim _⟩,lim _⟩
  have zero : act (act (Sparse.P i) (markTag (fixed a))) f = diag bot := by
    funext j
    rcases j with ⟨m,_|j⟩
    · rw [main]; funext x; apply propext
      exact ⟨fun t => False.elim (e ((hit a i).mp t.1)),fun t => False.elim t⟩
    exact silent _ _
  rw [zero]; exact q.base _

variable (r₀)
def big (y : Row) : Policy := fun t q =>
  validTag t ∧ (q = top ∨ ∃ r, t = fixed r) ∧
  (t = fixed (carrier r₀) → q.holds start y ∨ ∃ i ∈ privateTags, q.holds start (Sparse.P i)) ∧
  (∀ i ∈ privateTags, t = fixed i → q = (cap r₀) ∨ reduced q)
def little (y : Row) (i : Ty) : Policy := fun t q => big r₀ y t q ∧ (t = fixed i → reduced q)

theorem total (y) (a : Letters) (u : validTag a) : big r₀ y a top :=
  ⟨u,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩


theorem spare {i} (p : i ∈ privateTags) :
    i.ok 0 ∧ i ≠ (carrier r₀) ∧ i ≠ other (carrier r₀) := by
  obtain ⟨o,_,b⟩ := Probes.fresh p
  refine ⟨o,?_,?_⟩ <;> intro h <;> subst i <;>
    simp [Probes.width,carrier,other,vv] at b

theorem privateOne (y) (e : i ∈ privateTags) : big r₀ y (fixed i) (cap r₀) :=
  ⟨fun _ => ((spare r₀) e).1,.inr ⟨_,rfl⟩,fun a => False.elim (((spare r₀) e).2.1 (sameTag a)),
    fun _ _ _ => .inl rfl⟩

theorem separate (y) (e : i ∈ privateTags) (n) :
    holds (little r₀ y i) (carrier r₀) initial n (Sparse.P i) ∧ ¬holds (big r₀ y) (carrier r₀) initial n (Sparse.P i) :=
  ⟨admit (r₀ := r₀) (fun t v => ⟨total r₀ _ t (allTags N t v).1,fun _ => .inl rfl⟩)
    (fun _ _ h => h.1.2.1) (fun _ h => (h.2 rfl).imp_right (fun ⟨b,v,z⟩ => ⟨b,v.up (by decide),z⟩)) n, fails ((spare r₀) e).1 (privateOne r₀ y e) n⟩

end F17.OffSpine.Arity
