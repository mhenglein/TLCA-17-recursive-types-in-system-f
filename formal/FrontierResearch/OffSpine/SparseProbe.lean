import FrontierResearch.OffSpine.Mask

/-! Pair test for the exact mixed carrier of Branching.mixedTyped.
The selector ignores the binary argument. The handler supplies bottom there. -/
namespace F17.OffSpine.Sparse
open Pure.Model Arrays
open Diagonal (code key hit vv other)
open Tags (ap absD cb cp bot constFin finAp closedAbs closedAp eval)
open Tags.Boundary (finId)
open Ty (var)
open Branching (J2 V2 N2 well)
open Pairs (word readAt rc rf covers feed feedClosed supply supplyAt)
open Rows (pack prefixAt prefixPos)

def select (c : Ty) := absD (fun _ => absD (fun h => absD (fun _ => absD (fun _ => ap h (readAt c)))))
theorem cf (c) : Tags.Fin (fun h => absD (fun _ => absD (fun _ => ap h (readAt c)))) :=
  fun x u => finAp finId (constFin _) x (cod (cod u))
theorem cc (c) : Closed (select c) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (cf c) (fun _ h =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ => closedAp h _))))
theorem selectAt (c i) {h z x} (a : Closed z) (b : Closed h) (d : Closed x) :
    ap (ap (ap (ap (select c) (code i)) h) z) x = ap h (readAt c) := by
  rw [select,eval (constFin _) (show Closed (code i) from cp _),eval (cf c) b,
    eval (constFin _) a,eval (constFin _) d]

variable {W : Policy} {n : Stage} {i : Ty}

theorem selectPass {c} (o : validTag c) (t : W c top) (σ n) :
    holds W (J2 (var 0)) σ n (fun j => select (c j.1)) := by
  intro m _ a _ q _ l _ h b g s us z cz _ r e x d _
  have u : act (act (act (act (fun j => select (c j.1)) (markTag a)) h) z) x =
      act h (fun j => readAt (c j.1)) := funext fun j => selectAt _ _ (cz j) (b j) (d j)
  rw [u]
  apply g r (move us e) (fun j => readAt (c j.1)) (fun _ => rc _)
  intro p _ s cs hs
  have v : act (fun j => readAt (c j.1)) s = act (act s (markTag c)) (diag bot) :=
    funext fun j => eval (rf _) (cs j)
  rw [v]
  exact hs p (stay _) c o top t p (stay _) (diag bot) (fun _ => cb) trivial

def ask (v : D) (a c : Ty) := ap (ap (ap (ap v (code a)) (select c)) bot) bot
def check (m : Nat) (i : Ty) (t v : D) : D :=
  fun _ => t (key i) ∧ covers m (ask v)
def pair (m i) := absD (fun t => absD (check m i t))
def P (i : Ty) : Row := fun j => Rows.solo (pair j.1 i) j.2

theorem checkFin (m i) {t v} (a : Tags.Fin t) (b : Tags.Fin v) :
    Tags.Fin (fun x => check m i (t x) (v x)) :=
  fun x _ => both (a x _) (Joins.every (keys m)
    (fun l y => ∀ c ∈ keys m, ask (v y) l c (key (word l c))) (fun l =>
      Joins.every (keys m) (fun c y => ask (v y) l c (key (word l c))) (fun _ =>
        finAp (finAp (finAp (finAp b (constFin _)) (constFin _)) (constFin _)) (constFin _) x _)))
theorem pf (m i) : Tags.Fin (fun t => absD (check m i t)) :=
  fun x u => checkFin m i finId (constFin (hull (dom u))) x (cod u)
theorem pc (m i) : Closed (pair m i) :=
  closedAbs (pf m i) (fun _ _ => closedAbs (checkFin m i (constFin _) finId)
    (fun _ _ => fun _ _ _ h => h))
theorem goodP (i) : good (P i) := fun _ => Rows.soloGood (pc _ _) _
theorem run (m i a) {v} (g : Closed v) :
    ap (ap (pair m i) (code a)) v = check m i (code a) v := by
  rw [pair,eval (pf m i) (show Closed (code a) from cp _),
    eval (checkFin m i (constFin _) finId) g]

theorem feedPass (a : Letters) (σ n) :
    holds W (H (var 0)) (extendAt 0 one σ) n (fun j => feed j.2 (code (a j.1))) := by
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
  change one.holds l _
  refine ⟨always (fun m => ⟨Rows.low (x := Rows.paint (s m)) (.inr ⟨_,rfl⟩),?_⟩),always ?_⟩
  · intro i v
    have p := (hit (s m) i).mp v
    subst i
    change Rows.paint (s m) (some (s m)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro m i j e d
    have a (k) (v : Rows.paint (s m) (some k) ≠ bot) : k = s m :=
      Classical.byContradiction fun u => v (by simp [Rows.paint,u])
    exact (a i e).trans (a j d).symm

def out (j : Rows.Slot) (i : Ty) (a z : D) := ap (ap (ap (ap z (code i)) (feed j a)) bot) bot
def call (j i a) := fun z => absD (fun _ => absD (fun _ => out j i a z))
def handler (j i) := absD (fun a => absD (call j i a))
theorem ofn (j i) {a z} (h : Tags.Fin a) (g : Tags.Fin z) :
    Tags.Fin (fun x => out j i (a x) (z x)) :=
  finAp (finAp (finAp (finAp g (constFin _)) (by
    intro x u
    exact finAp (constFin (hull (dom u)))
      (Rows.packFin (.poly .stop) (y := fun b => prefixAt j (a b))
        (fun _ => Rows.componentFin _ (Finite.consFin h (constFin _)))) x (cod u))) (constFin _)) (constFin _)
theorem cf1 (j i) : Tags.Fin (fun a => absD (call j i a)) :=
  fun x u => ofn j i finId (constFin (hull (dom u))) x (cod (cod (cod u)))
theorem cf2 (j i a) : Tags.Fin (call j i a) :=
  fun x u => ofn j i (constFin a) finId x (cod (cod u))
theorem hc (j i) : Closed (handler j i) :=
  closedAbs (cf1 _ _) (fun _ _ => closedAbs (cf2 _ _ _) (fun _ g =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
      closedAp (closedAp (closedAp (closedAp g _) _) _) _))))
theorem invoke (j i a) {z u p} (h : Closed z) (b : Closed u) (v : Closed p) :
    ap (ap (ap (ap (handler j i) (code a)) z) u) p = out j i (code a) z := by
  rw [handler,eval (cf1 _ _) (show Closed (code a) from cp _),eval (cf2 _ _ _) h,
    call,eval (constFin _) b,eval (constFin _) v]

theorem answers (i a c) :
    ask (handler none i) a c = code (word a c) := by
  rw [ask,invoke _ _ _ (cc _) cb cb,out,selectAt _ _ cb (feedClosed _ _) cb,feed,
    eval (finAp finId (constFin _)) (rc _),readAt,supply,
    eval (rf _) (Rows.packClosed (.poly .stop) (prefixPos _ _))]
  exact supplyAt _ _ _ cb

theorem handlerPass (o : i.ok 0) (g : W (fixed i) one) (n) :
    holds W (V2 (var 0)) (extendAt 0 one initial) n (fun j => handler j.2 i) := by
  intro m _ a _ q _ r _ z c h l e u b _ s f x d _
  have t : act (act (act (act (fun j => handler j.2 i) (markTag a)) z) u) x =
      act (act (act (act z (markTag (fixed i))) (fun j => feed j.2 (code (a j.1)))) (diag bot)) (diag bot) :=
    funext fun j => invoke _ _ _ (c j) (b j) (d j)
  rw [t]
  exact h s (move e f) (fixed i) (fun _ => o) one g s (stay _)
    _ (fun _ => feedClosed _ _) (feedPass a _ _) s (stay _) (diag bot) (fun _ => cb) (basic _ _ _ _) s (stay _) _ (fun _ => cb) (q.base _)

def seen (i : Ty) (x : D) := ap (ap x (code i)) (handler none i) .ground
theorem sees (i m) : seen i (P i (m,none)) := by
  change ap (ap (pair m i) (code i)) (handler none i) .ground
  rw [run _ _ _ (hc _ _)]
  refine ⟨Ent.refl,fun a _ c _ => ?_⟩
  rw [answers]; exact Ent.refl
theorem unseen (o : i.ok 0) (g : W (fixed i) one) {x} (h : holds W N2 initial n x) :
    Soon (fun m => ¬seen i (x (m,none))) := by
  have e := h n (stay _) (fixed i) (fun _ => o) one g n (stay _)
    (fun j => handler j.2 i) (fun _ => hc _ _) (handlerPass o g _)
  exact (show one.holds n _ from e).1.imp fun _ z => z.1
theorem fails (o : i.ok 0) (g : W (fixed i) one) (n) : ¬holds W N2 initial n (P i) := by
  intro h
  obtain ⟨m,y⟩ := unseen o g h
  exact y m (Nat.le_refl _) (sees i m)

theorem admit (tags : ∀ a : Letters, (∀ m, a m ∈ keys m) → W a top)
    (const : ∀ t q, W t q → q = top ∨ ∃ r, t = fixed r)
    (opts : ∀ q, W (fixed i) q → q = top ∨ ∃ b, Rate 1 b ∧ q = band b) (n) :
    holds W N2 initial n (P i) := by
  intro r _ t _ q v l _ f c h
  rcases const _ _ v with rfl|⟨a,rfl⟩
  · trivial
  have silent (m j) : act (act (P i) (markTag (fixed a))) f (m,some j) = bot :=
    (congrArg (fun y => ap y (f (m,some j))) (Tags.apBot (code a))).trans (Tags.apBot _)
  have main (m) : act (act (P i) (markTag (fixed a))) f (m,none) =
      check m i (code a) (f (m,none)) := run _ _ _ (c _)
  by_cases e : a = i
  · subst a
    rcases opts _ v with rfl|⟨b,y,rfl⟩
    · trivial
    obtain ⟨s,t,u,w,z⟩ := Pairs.miss (n := l) y
    have g := h l (stay _) s (allTags i _ u).1 top (tags _ u)
      l (stay _) (fun j => select (t j.1)) (fun _ => cc _)
      (selectPass (allTags i _ w).1 (tags _ w) _ _)
      l (stay _) (diag bot) (fun _ => cb) (basic _ _ _ _)
      l (stay _) (diag bot) (fun _ => cb) trivial
    have offMain := (z.and (invisible (show (band b).holds l _ from g))).imp
      (fun m p => p.2 _ p.1)
    have zero : Soon (fun m => act (act (P i) (markTag (fixed i))) f (m,none) = bot) := by
      apply offMain.imp
      intro m p
      rw [main]
      funext a; apply propext
      exact ⟨fun d => False.elim (p (d.2 _ (u m) _ (w m))),fun d => False.elim d⟩
    have lim (b) : limits b (act (act (P i) (markTag (fixed i))) f) :=
      always (fun m j _ a => by rw [silent]; exact fun v => v)
    exact ⟨⟨zero.imp (fun m p => by rw [p]; exact ⟨fun v => v,fun _ v => False.elim v⟩),
      start,lim _⟩,lim _⟩
  have zero : act (act (P i) (markTag (fixed a))) f = diag bot := by
    funext j
    rcases j with ⟨m,_|j⟩
    · rw [main]; funext x; apply propext
      exact ⟨fun t => False.elim (e ((hit a i).mp t.1)),fun t => False.elim t⟩
    exact silent _ _
  rw [zero]; exact q.base _

def big (y : Row) : Policy := fun t q =>
  validTag t ∧ (q = top ∨ ∃ r, t = fixed r) ∧
  (t = fixed N2 → q.holds start y ∨ ∃ i ∈ privateTags, q.holds start (P i)) ∧
  (∀ i ∈ privateTags, t = fixed i → q = one ∨ reduced q)
def little (y : Row) (i : Ty) : Policy := fun t q => big y t q ∧ (t = fixed i → reduced q)

theorem total (y) (a : Letters) (u : validTag a) : big y a top :=
  ⟨u,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩


theorem spare {i} (p : i ∈ privateTags) :
    i.ok 0 ∧ i ≠ N2 ∧ i ≠ other N2 := by
  obtain ⟨o,_,b⟩ := Probes.fresh p
  refine ⟨o,?_,?_⟩ <;> intro h <;> subst i <;>
    simp [Probes.width,N2,other,vv] at b

theorem privateOne (y) (e : i ∈ privateTags) : big y (fixed i) one :=
  ⟨fun _ => (spare e).1,.inr ⟨_,rfl⟩,fun a => False.elim ((spare e).2.1 (sameTag a)),
    fun _ _ _ => .inl rfl⟩

theorem separate (y) (e : i ∈ privateTags) (n) :
    holds (little y i) N2 initial n (P i) ∧ ¬holds (big y) N2 initial n (P i) :=
  ⟨admit (fun t v => ⟨total _ t (allTags N t v).1,fun _ => .inl rfl⟩)
    (fun _ _ h => h.1.2.1) (fun _ h => (h.2 rfl).imp_right (fun ⟨b,v,z⟩ => ⟨b,v.up (by decide),z⟩)) n, fails (spare e).1 (privateOne y e) n⟩

end F17.OffSpine.Sparse
