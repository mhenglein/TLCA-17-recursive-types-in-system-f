import FrontierResearch.OffSpine.Constructor

/-! Two-letter probe for the single H₀ argument. Checks separation and
the counting implication. The syntax induction is in notes/off-spine.md. -/
namespace F17.OffSpine.Pairs
open Pure.Model Arrays
open Diagonal (code key hit vv other)
open Tags (ap absD cb cp bot constFin finAp closedAbs closedAp eval)
open Tags.Boundary (finId)
open Ty (var)
open Rows (pack prefixAt prefixPos)

def word (a c : Ty) := Ty.arr a (.arr c vv)
def readAt (c : Ty) := absD (fun s => ap (ap s (code c)) bot)
theorem rf (c) : Tags.Fin (fun s => ap (ap s (code c)) bot) :=
  finAp (finAp finId (constFin _)) (constFin _)
theorem rc (c) : Closed (readAt c) :=
  closedAbs (rf c) (fun _ h => closedAp (closedAp h _) _)

def choose (c : Ty) := absD (fun _ => absD (fun h => absD (fun _ => ap h (readAt c))))
theorem cf (c) : Tags.Fin (fun h => absD (fun _ => ap h (readAt c))) :=
  fun x u => finAp finId (constFin _) x (cod u)
theorem cc (c) : Closed (choose c) :=
  closedAbs (constFin _) (fun _ _ => closedAbs (cf c) (fun _ h =>
    closedAbs (constFin _) (fun _ _ => closedAp h _)))
theorem chooseAt (c i) {h x} (b : Closed h) (d : Closed x) :
    ap (ap (ap (choose c) (code i)) h) x = ap h (readAt c) := by
  rw [choose,eval (constFin _) (show Closed (code i) from cp _),eval (cf c) b,
    eval (constFin _) d]

variable {W : Policy} {n : Stage} {i : Ty}

theorem choosePass {c} (o : validTag c) (t : W c top) (σ n) :
    holds W (J (var 0)) σ n (fun j => choose (c j.1)) := by
  intro m _ a _ q _ l _ h b g r e x d _
  have u : act (act (act (fun j => choose (c j.1)) (markTag a)) h) x =
      act h (fun j => readAt (c j.1)) := funext fun j => chooseAt _ _ (b j) (d j)
  rw [u]
  apply g r e (fun j => readAt (c j.1)) (fun _ => rc _)
  intro p _ s cs hs
  have v : act (fun j => readAt (c j.1)) s = act (act s (markTag c)) (diag bot) :=
    funext fun j => eval (rf _) (cs j)
  rw [v]
  exact hs p (stay _) c o top t p (stay _) (diag bot) (fun _ => cb) trivial

def ask (v : D) (a c : Ty) := ap (ap (ap (ap v (code a)) (choose c)) bot) bot
def covers (m : Nat) (f : Ty → Ty → D) :=
  ∀ a ∈ keys m, ∀ c ∈ keys m, f a c (key (word a c))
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

def supply (j : Rows.Slot) (a : D) := pack (.poly .stop) (prefixAt j a)
def feed (j a) := absD (fun g => ap g (supply j a))
theorem feedClosed (j a) : Closed (feed j a) :=
  closedAbs (finAp finId (constFin _)) (fun _ h => closedAp h _)
theorem supplyAt (j a c) {x} (g : Closed x) :
    ap (ap (supply j (code a)) (code c)) x = Rows.paint (word a c) j := by
  rw [supply,Rows.packAt _ (prefixPos _ _) _ g,pack,prefixAt,Finite.joinCode,Finite.joinCode]
  exact congrFun (Rows.color _) j

theorem feedPass (a : Letters) (σ n) :
    holds W (H (var 0)) (extendAt 0 full σ) n (fun j => feed j.2 (code (a j.1))) := by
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
  change full.holds l _
  let b : Stage := ⟨fun m => [s m],1,fun _ => by simp⟩
  refine ⟨always (fun m => ⟨Rows.low (x := Rows.paint (s m)) (.inr ⟨_,rfl⟩),?_⟩),b,always ?_⟩
  · intro i v
    have p := (hit (s m) i).mp v
    subst i
    change Rows.paint (s m) (some (s m)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro m i v a
    have h : i ≠ s m := by simpa [b] using v
    change ¬Rows.paint (s m) (some i) a
    simp only [Rows.paint,if_neg h]; exact fun h => h

def out (j : Rows.Slot) (i : Ty) (a z : D) := ap (ap (ap z (code i)) (feed j a)) bot
def call (j i a) := fun z => absD (fun _ => absD (fun _ => out j i a z))
def handler (j i) := absD (fun a => absD (call j i a))
theorem ofn (j i) {a z} (h : Tags.Fin a) (g : Tags.Fin z) :
    Tags.Fin (fun x => out j i (a x) (z x)) :=
  finAp (finAp (finAp g (constFin _)) (by
    intro x u
    exact finAp (constFin (hull (dom u)))
      (Rows.packFin (.poly .stop) (y := fun b => prefixAt j (a b))
        (fun _ => Rows.componentFin _ (Finite.consFin h (constFin _)))) x (cod u))) (constFin _)
theorem cf1 (j i) : Tags.Fin (fun a => absD (call j i a)) :=
  fun x u => ofn j i finId (constFin (hull (dom u))) x (cod (cod (cod u)))
theorem cf2 (j i a) : Tags.Fin (call j i a) :=
  fun x u => ofn j i (constFin a) finId x (cod (cod u))
theorem hc (j i) : Closed (handler j i) :=
  closedAbs (cf1 _ _) (fun _ _ => closedAbs (cf2 _ _ _) (fun _ g =>
    closedAbs (constFin _) (fun _ _ => closedAbs (constFin _) (fun _ _ =>
      closedAp (closedAp (closedAp g _) _) _))))
theorem invoke (j i a) {z u p} (h : Closed z) (b : Closed u) (v : Closed p) :
    ap (ap (ap (ap (handler j i) (code a)) z) u) p = out j i (code a) z := by
  rw [handler,eval (cf1 _ _) (show Closed (code a) from cp _),eval (cf2 _ _ _) h,
    call,eval (constFin _) b,eval (constFin _) v]

theorem answers (i a c) :
    ask (handler none i) a c = code (word a c) := by
  rw [ask,invoke _ _ _ (cc _) cb cb,out,chooseAt _ _ (feedClosed _ _) cb,feed,
    eval (finAp finId (constFin _)) (rc _),readAt,supply,
    eval (rf _) (Rows.packClosed (.poly .stop) (prefixPos _ _))]
  exact supplyAt _ _ _ cb

theorem handlerPass (o : i.ok 0) (g : W (fixed i) full) (n) :
    holds W (V (var 0)) (extendAt 0 full initial) n (fun j => handler j.2 i) := by
  intro m _ a _ q _ r _ z c h l e u b _ s f x d _
  have t : act (act (act (act (fun j => handler j.2 i) (markTag a)) z) u) x =
      act (act (act z (markTag (fixed i))) (fun j => feed j.2 (code (a j.1)))) (diag bot) :=
    funext fun j => invoke _ _ _ (c j) (b j) (d j)
  rw [t]
  exact h s (move e f) (fixed i) (fun _ => o) full g s (stay _)
    _ (fun _ => feedClosed _ _) (feedPass a _ _) s (stay _) _ (fun _ => cb) (q.base _)

def seen (i : Ty) (x : D) := ap (ap x (code i)) (handler none i) .ground
theorem sees (i m) : seen i (P i (m,none)) := by
  change ap (ap (pair m i) (code i)) (handler none i) .ground
  rw [run _ _ _ (hc _ _)]
  refine ⟨Ent.refl,fun a _ c _ => ?_⟩
  rw [answers]; exact Ent.refl
theorem unseen (o : i.ok 0) (g : W (fixed i) full) {x} (h : holds W N initial n x) :
    Soon (fun m => ¬seen i (x (m,none))) := by
  have e := h n (stay _) (fixed i) (fun _ => o) full g n (stay _)
    (fun j => handler j.2 i) (fun _ => hc _ _) (handlerPass o g _)
  exact (show full.holds n _ from e).1.imp fun _ z => z.1
theorem fails (o : i.ok 0) (g : W (fixed i) full) (n) : ¬holds W N initial n (P i) := by
  intro h
  obtain ⟨m,y⟩ := unseen o g h
  exact y m (Nat.le_refl _) (sees i m)

theorem distinct (m) : (keys m).Nodup := by
  have a : N ∉ Probes.supply 1 (m+1) := fun v => (fresh v).2.1 rfl
  have g : other N ∉ Probes.supply 1 (m+1) := fun v => (fresh v).2.2 rfl
  exact List.nodup_cons.mpr ⟨by simp [Ne.symm (Diagonal.differs N).2,a],
    List.nodup_cons.mpr ⟨g,Probes.distinct _ _⟩⟩

theorem miss {b n} (h : Rate 1 b) :
    ∃ a c : Letters, (∀ m, a m ∈ keys m) ∧ (∀ m, c m ∈ keys m) ∧
      Soon (fun m => word (a m) (c m) ∉ plus b (Stage.sets n) m) := by
  obtain ⟨r,g⟩ := (h.add (n.cost.up (Nat.zero_le _))).spare distinct
    (fun m => by simp [keys,size,Probes.size])
  have pick (m) : ∃ a c, a ∈ keys m ∧ c ∈ keys m ∧
      (r ≤ m → word a c ∉ plus b n.sets m) := by
    by_cases e : r ≤ m
    · obtain ⟨s,u,v⟩ := g m e
      obtain ⟨a,p,t,z,rfl⟩ := Finite.step.mp u
      obtain ⟨c,q,y,d,rfl⟩ := Finite.step.mp z
      simp [Finite.words] at d; subst y; exact ⟨a,c,p,q,fun _ => v⟩
    exact ⟨N,N,by simp [keys],by simp [keys],fun h => False.elim (e h)⟩
  have u (m) := Classical.choose_spec (Classical.choose_spec (pick m))
  exact ⟨fun m => Classical.choose (pick m),fun m => Classical.choose (Classical.choose_spec (pick m)),
    fun m => (u m).1,fun m => (u m).2.1,r,fun m e => (u m).2.2 e⟩

/-- Only these properties of the smaller policy are needed. -/
theorem admit (tags : ∀ a : Letters, (∀ m, a m ∈ keys m) → W a top)
    (const : ∀ t q, W t q → q = top ∨ ∃ r, t = fixed r)
    (opts : ∀ q, W (fixed i) q → q = top ∨ ∃ b, Rate 1 b ∧ q = band b) (n) :
    holds W N initial n (P i) := by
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
    obtain ⟨s,t,u,w,z⟩ := miss (n := l) y
    have g := h l (stay _) s (allTags i _ u).1 top (tags _ u)
      l (stay _) (fun j => choose (t j.1)) (fun _ => cc _)
      (choosePass (allTags i _ w).1 (tags _ w) _ _)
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

/-- Full support for one comparison row rules out covering a whole
row or column of pairs, even if the direction varies by copy. -/
theorem thin {x : Row} (p : full.holds n x) (f : Nat → Ty → Ty → D)
    (d : ∀ m, (∀ a ∈ keys m, Rows.Below (f m a (other N)) (x (m,none))) ∨
               (∀ c ∈ keys m, Rows.Below (f m (other N) c) (x (m,none)))) :
    Soon (fun m => ¬covers m (f m)) := by
  obtain ⟨s,u⟩ := p.2
  obtain ⟨b,h⟩ := s.cost
  have late : Soon (fun m => b ≤ m) := ⟨b,fun _ a => a⟩
  apply ((p.1.and u).and late).imp
  intro m a v
  have o : other N ∈ keys m := by simp [keys]
  have count (g : Ty → Ty) (i : ∀ x y, g x = g y → x = y)
      (j : ∀ t ∈ keys m, x (m,none) (key (g t))) : False := by
    have nodup : ((keys m).map g).Nodup := by
      rw [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun {x y} ne e => ne (i x y e)) (distinct m)
    have sub : (keys m).map g ⊆ s.sets m := by
      intro z e
      obtain ⟨t,r,rfl⟩ := List.mem_map.mp e
      apply Classical.byContradiction
      intro out
      exact a.1.2 _ out .ground (a.1.1.2 _ (j t r))
    have len := Nat.le_trans (nodup.length_le_of_subset sub) (h m)
    have le := a.2
    simp [keys,Probes.size] at len
    omega
  rcases d m with l|r
  · exact count (fun t => word t (other N)) (fun _ _ e => (Ty.arr.inj e).1)
      (fun t e => l t e _ (v t e _ o))
  exact count (word (other N)) (fun _ _ e => (Ty.arr.inj (Ty.arr.inj e).2).1)
    (fun t e => r t e _ (v _ o t e))

/-- Replace the probes only. Keep the original degree-zero bands. -/
def big (y : Row) : Policy := fun t q =>
  (∀ m, t m ∈ keys m) ∧ (q = top ∨ ∃ r, t = fixed r) ∧
  (t = fixed N → q.holds start y ∨ ∃ i ∈ privateTags, q.holds start (P i)) ∧
  (∀ i ∈ privateTags, t = fixed i → q = full ∨ reduced q)
def little (y : Row) (i : Ty) : Policy := fun t q => big y t q ∧ (t = fixed i → reduced q)

theorem total (y) (a : Letters) (u : ∀ m, a m ∈ keys m) : big y a top :=
  ⟨u,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩

theorem separate (y) (e : i ∈ privateTags) (n) :
    holds (little y i) N initial n (P i) ∧ ¬holds (big y) N initial n (P i) := by
  constructor
  · refine admit (fun _ h => ⟨total _ _ h,fun _ => .inl rfl⟩) (fun _ _ h => h.1.2.1) ?_ n
    intro q v
    rcases v.2 rfl with r|⟨b,d,r⟩
    · exact .inl r
    exact .inr ⟨b,d.up (Nat.zero_le _),r⟩
  · have p := actual.privateAt i e
    exact fails p.1 ⟨p.2.1,p.2.2.1,fun u => False.elim ((fresh e).2.1 (sameTag u)),
      p.2.2.2.2⟩ n

open Diagonal (val closedVal)
open Finite (mark)

/-- The previous reader only uses the first letter. -/
theorem oldAsk (a c : Ty) (ξ ρ : Env) :
    ask (val (mark N reader) ξ ρ) a c = ap (ρ 1) (readAt a) := by
  unfold ask reader
  rw [mark,betaG (show Closed (code a) from cp _),mark,betaL (cc _),mark,betaL cb,mark,betaL cb]
  rfl

theorem oldQuiet {q : Can} {h : Row} {σ}
    (o : W (fixed (other N)) top)
    (b : ∀ x, q.holds n x → full.holds n x)
    (p : holds W (H (var 0)) (extendAt 0 q σ) n h) (ξ ρ : Arrays.Slot → Env)
    (d : ∀ j, ρ j 1 = h j) :
    Soon (fun m => ¬covers m (ask (val (mark N reader) (ξ (m,none)) (ρ (m,none))))) := by
  have v := p n (stay _) (diag (readAt (other N))) (fun _ => rc _) (by
    intro r _ s g u
    have e : act (diag (readAt (other N))) s =
        act (act s (markTag (fixed (other N)))) (diag bot) := funext fun j => eval (rf _) (g j)
    rw [e]
    exact u r (stay _) _ (fun _ => (Diagonal.differs N).1) top o r (stay _)
      _ (fun _ => cb) trivial)
  apply thin (b _ v)
  intro m
  right
  intro c _
  rw [oldAsk,d]
  exact Rows.same _

def two (i : Ty) : Can where
  holds _ x := x = diag bot ∨ x = P i
  base _ := .inl rfl
  later _ h := h

theorem offTag {d : Ty} (e : d ≠ i) (f : Row) (g : good f) :
    act (act (P i) (markTag (fixed d))) f = diag bot := by
  funext j
  rcases j with ⟨m,_|l⟩
  · change ap (ap (pair m i) (code d)) (f (m,none)) = bot
    rw [run _ _ _ (g _)]
    funext x; apply propext
    exact ⟨fun t => False.elim (e ((hit d i).mp t.1)),fun h => False.elim h⟩
  exact (congrArg (fun y => ap y (f (m,some l))) (Tags.apBot (code d))).trans (Tags.apBot _)

theorem oldProbe {y σ q h} (e : i ∈ privateTags) (v : big y (fixed i) q)
    (c : good h) (p : holds (big y) (H (var 0)) (extendAt 0 q σ) n h)
    (ξ ρ : Arrays.Slot → Env) (a : ∀ j, Valid (ξ j)) (r : ∀ j, Valid (ρ j)) :
    q.holds n (act (act (act (fun j => val (mark N query) (ξ j) (ρ j))
      (markTag (fixed i))) h) (P i)) := by
  let u := fun j => push (code i) (ξ j)
  let l := fun j => push (P i j) (push (h j) (ρ j))
  let f := fun j => val (mark N reader) (u j) (l j)
  have ci : Closed (code i) := cp _
  have g : good f := fun j =>
    closedVal _ ((a j).pushD ci) (((r j).pushD (c j)).pushD (goodP _ j))
  have z : act (act (act (fun j => val (mark N query) (ξ j) (ρ j))
      (markTag (fixed i))) h) (P i) = act (act (P i) (markTag (fixed i))) f := by
    funext j
    change ap (ap (ap (val (mark N query) _ _) (code i)) (h j)) (P i j) = _
    rw [query,mark,betaG ci,mark,betaL (c j),mark,betaL (goodP _ j)]
    rfl
  rw [z]
  have a0 := total y (fixed (other N)) (fun _ => by simp [fixed,keys])
  have silent (m j) : act (act (P i) (markTag (fixed i))) f (m,some j) = bot :=
    (congrArg (fun y => ap y (f (m,some j))) (Tags.apBot (code i))).trans (Tags.apBot _)
  have quiet (b : ∀ x, q.holds n x → full.holds n x) :
      full.holds n (act (act (P i) (markTag (fixed i))) f) := by
    have t := oldQuiet a0 b p u l (fun _ => rfl)
    refine ⟨t.imp ?_,start,always ?_⟩
    · intro m bad
      have empty (x) : ¬act (act (P i) (markTag (fixed i))) f (m,none) x := by
        change ¬ap (ap (pair m i) (code i)) (f (m,none)) x
        rw [run _ _ _ (g _)]
        exact fun y => bad y.2
      exact ⟨empty _,fun _ y => False.elim (empty _ y)⟩
    · intro m j _ x
      rw [silent]; exact fun y => y
  rcases v.2.2.2 _ e rfl with rfl|rfl|⟨b,_,rfl⟩
  · exact quiet (fun _ h => h)
  · trivial
  exact ⟨quiet (fun _ h => h.1),always (fun m j _ x => by rw [silent]; exact fun y => y)⟩

theorem oldQuery {y σ} (e : i ∈ privateTags)
    (ξ ρ : Arrays.Slot → Env) (a : ∀ j, Valid (ξ j)) (r : ∀ j, Valid (ρ j)) :
    holds (big y) (J (var 0)) (extendAt 0 (two i) σ) n
      (fun j => val (mark N query) (ξ j) (ρ j)) := by
  intro m _ t _ q v l _ h c p b lb x g d
  rcases v.2.1 with rfl|⟨j,rfl⟩
  · trivial
  by_cases eq : j = i
  · subst j
    rcases (show (two i).holds b x from d) with rfl|rfl
    · have z : act (act (act (fun j => val (mark N query) (ξ j) (ρ j))
          (markTag (fixed i))) h) (diag bot) = diag bot := by
        funext j
        change ap (ap (ap (val (mark N query) _ _) (code i)) (h j)) bot = bot
        rw [query,mark,betaG (show Closed (code i) from cp _),mark,betaL (c j),mark,betaL cb]
        change ap (ap bot _) _ = bot
        rw [Tags.apBot,Tags.apBot]
      rw [z]; exact q.base _
    exact oldProbe e v c (later lb p) ξ ρ a r
  let f := fun k => val (mark N reader) (push (code j) (ξ k)) (push (x k) (push (h k) (ρ k)))
  have cj : Closed (code j) := cp _
  have cf : good f := fun k => closedVal _ ((a k).pushD cj) (((r k).pushD (c k)).pushD (g k))
  have z : act (act (act (fun k => val (mark N query) (ξ k) (ρ k))
      (markTag (fixed j))) h) x = act (act x (markTag (fixed j))) f := by
    funext k
    change ap (ap (ap (val (mark N query) _ _) (code j)) (h k)) (x k) = _
    rw [query,mark,betaG cj,mark,betaL (c k),mark,betaL (g k)]
    rfl
  rw [z]
  rcases (show (two i).holds b x from d) with rfl|rfl
  · rw [actBot,actBot]; exact q.base _
  rw [offTag eq _ cf]; exact q.base _

/-- The exact constructor from the one-letter counterexample passes
the replacement large policy, even for an arbitrary distinguished row. -/
theorem restored (y n) : holds (big y) N initial n (diag w) := by
  intro m _ t o q v l _ f c g
  rcases v.2.1 with rfl|⟨d,rfl⟩
  · trivial
  obtain ⟨i,e,b⟩ := Rows.either [] d
  have tag : big y (fixed N) (two i) :=
    ⟨fun _ => by simp [fixed,keys],.inr ⟨_,rfl⟩,fun _ => .inr ⟨i,e,.inr rfl⟩,
      fun _ h x => False.elim ((fresh h).2.1 (sameTag x.symm))⟩
  let ξ := push (code d) (Diagonal.coded (Diagonal.base N))
  let ρ := fun j => push (f j) (push bot Stream.Raw.empty)
  have cd : Closed (code d) := cp _
  have gx : Valid ξ := (Diagonal.valid _).pushD cd
  have gr : ∀ j, Valid (ρ j) := fun j => (Stream.Raw.valid.pushD cb).pushD (c j)
  let z := fun j => val (mark N query) ξ (ρ j)
  have cz : good z := fun j => closedVal _ gx (gr j)
  let u : Row := fun j => absD (fun x => ap (ap x (code d)) (f j))
  have fu (j) : Tags.Fin (fun x => ap (ap x (code d)) (f j)) :=
    finAp (finAp finId (constFin _)) (constFin _)
  have cu : good u := fun j => closedAbs (fu j) (fun _ h => closedAp (closedAp h _) _)
  have on : N.ok 0 := by simp [N,V,J,H,S,Ty.ok,Ty.liftAt]
  have hn : Diagonal.tag (Finite.pick N N) ξ = code N := by
    have a : Diagonal.legal (Diagonal.extend d (Diagonal.base N)) := by
      intro j; cases j
      · exact o 0
      · exact (Diagonal.differs N).1
    unfold ξ
    rw [Finite.same,Diagonal.envEq,Diagonal.packed a,Diagonal.literal on]
  have call : act (act (diag w) (markTag (fixed d))) f =
      act (act (act (act f (markTag (fixed N))) z) u) (diag bot) := by
    funext j
    change ap (ap w (code d)) (f j) = ap (ap (ap (ap (f j) (code N)) (z j)) (u j)) bot
    unfold w Diagonal.start Diagonal.raw constructor
    rw [mark,betaL cb,mark,betaG cd,mark,betaL (c j)]
    conv => rhs; rw [← hn]
    rfl
  rw [call]
  apply g l (stay _) (fixed N) (fun _ => on) (two i) tag
    l (stay _) z cz (oldQuery e (fun _ => ξ) ρ (fun _ => gx) gr)
    l (stay _) u cu _ l (stay _) _ (fun _ => cb) ((two i).base _)
  intro r _ x h p
  have eq : act u x = act (act x (markTag (fixed d))) f :=
    funext fun j => eval (fu j) (h j)
  rw [eq]
  rcases (show (two i).holds r x from p) with rfl|rfl
  · rw [actBot,actBot]; exact q.base _
  rw [offTag b _ c]; exact q.base _

theorem control :
    (∀ i ∈ privateTags, ∀ n, holds (little (diag w) i) N initial n (P i) ∧
      ¬holds (big (diag w)) N initial n (P i)) ∧
    (∀ n, ¬holds OffSpine.large N initial n (diag w) ∧
      holds (big (diag w)) N initial n (diag w)) :=
  ⟨fun _ e => separate _ e,fun n => ⟨counterexample.2.2 n,restored _ n⟩⟩

end F17.OffSpine.Pairs
