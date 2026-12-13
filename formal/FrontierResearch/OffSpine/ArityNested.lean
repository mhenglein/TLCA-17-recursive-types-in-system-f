import FrontierResearch.OffSpine.ArityInput

/-! The moving-pair argument uses only a finite uniform bound on
the mask's support. Its size need not be one. -/
namespace F17.OffSpine.Arity
open Pure.Model Arrays Transfer
open Diagonal (key code)
open Pairs (word)
open Tags (bot cb ap)
open Ty (var)
open Sparse (Live EnvOK Legal legalPanel lineMiss selector selSound selectAt
  child pair liveZero empty offTag)

variable {r₀ : Nat}

theorem limit {x} (h : limited r₀ x) : ∃ b : Stage, limits b.sets x := by
  classical
  obtain ⟨n,p⟩ := h
  have pick (m) : ∃ s : List Ty, s.length < count r₀ ∧
      (n ≤ m → ∀ i, x (m,some i) ≠ bot → i ∈ s) := by
    by_cases e : n ≤ m
    · obtain ⟨b,q,v⟩ := p m e
      exact ⟨b,q,fun _ => v⟩
    exact ⟨[],by simp [count],fun u => False.elim (e u)⟩
  exact ⟨⟨fun m => Classical.choose (pick m),count r₀,
    fun m => by simpa using Nat.le_of_lt (Classical.choose_spec (pick m)).1⟩,n,
    fun m u i o _ v => o ((Classical.choose_spec (pick m)).2 u i (Sparse.hot v))⟩

theorem missingCap {n x X b l} (v : Live (cap r₀) n x) (h : Mask r₀ n x X)
    (p : EnvOK (cap r₀) n b) (g : Legal l) (k) :
    ∃ a c, legal a ∧ legal c ∧ Soon fun m =>
      ¬Transfer.run x b (Sparse.panel l k a c) (m,none) (key (word (a m) (c m))) := by
  let r := Sparse.panel l k (fixed N) (fixed N)
  obtain ⟨s,y⟩ := limit (h.ok n (stay _) b r p (legalPanel g k legalN legalN)).2
  obtain ⟨t,z⟩ := h.upper
  let d := fun m => Classical.choose (h.letter m)
  obtain ⟨a,c,u,w,e,j⟩ := lineMiss (join t s) k d
  refine ⟨a,c,u,w,?_⟩
  apply (((v n (stay _) b _ p (legalPanel g k u w)).1.and z).and (y.and j)).imp
  intro m q hit
  let i := word (a m) (c m)
  have r1 : i ∉ t.sets m := fun h => q.2.2 (List.mem_append_left _ h)
  have r2 : i ∉ s.sets m := fun h => q.2.2 (List.mem_append_right _ h)
  have f := q.1.2 i r1 (b (m,some i)) (Sparse.panel l k a c m) (p.1 _) .ground (q.1.1.2 i hit)
  rw [Classical.choose_spec (h.letter m) i _ _ _ (e l m)] at f
  exact q.2.1 i r2 .ground f

theorem missing {i y q n x b l} (e : i ∈ privateTags)
    (v : big r₀ y (fixed i) q) (d : q ≠ top) (h : Safe r₀ q n x)
    (p : EnvOK q n b) (g : Legal l) (k) :
    ∃ a c, legal a ∧ legal c ∧ Soon fun m =>
      ¬Transfer.run x b (Sparse.panel l k a c) (m,none) (key (word (a m) (c m))) := by
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨s,f,rfl⟩
  · obtain ⟨X,u⟩ := h.2 rfl
    exact missingCap h.1 u p g k
  · contradiction
  obtain ⟨a,c,r,u,j⟩ := Pairs.miss (n := n) (f.up (by decide))
  exact ⟨a,c,r,u,(j.and (invisible (h.1 n (stay _) b _ p (legalPanel g k r u)))).imp
    fun m o => o.2 _ o.1⟩

variable {y : Row} {i : Ty} {q : Can} {n : Stage}

theorem selPass (k n σ) : rel (tests r₀ y i) (query r₀ (var 0)) σ (some q) n (Sparse.selector k) := by
  intro r e m _ t p _ v f l _ h c b w d u g z cz _ w2 e2 l2 d2 x cx _
  have eq := leaf e; subst r
  have eq := leaf f; subst v
  have eq := leaf d; subst w
  have ee := leaf e2; subst w2
  let z0 : F := fun _ _ a => Pairs.readAt (a k)
  have cz0 : sound (some q) z0 :=
    ⟨fun _ _ _ => Pairs.rc _,k+1,by simp,fun _ _ _ _ _ _ s =>
      congrArg Pairs.readAt (s _ (Nat.lt_succ_self _))⟩
  have matchZ : app (app (app (app (Sparse.selector k) (tag t)) h) z) x = app h z0 := by
    funext j a l
    exact selectAt _ _ (cz.1 j a l) (c.1 j a l) (cx.1 j a l)
  rw [matchZ]
  apply b _ (here _) _ (move g d2) z0 cz0
  intro v e r _ s cs hs
  have eq := leaf e; subst v
  have matchS : app z0 s = app (app s (tag (letter k))) zero := by
    funext j a l
    exact Tags.eval (Pairs.rf _) (cs.1 j a l)
  rw [matchS]
  exact hs _ (here _) _ (stay _) _ _ (project _ _ _ k)
    _ (here _) _ (stay _) zero (zeroSound _) trivial

theorem quiet (e : i ∈ privateTags) (v : big r₀ y (fixed i) q) {x}
    (h : Soon (fun m => ∀ j, x (m,j) = bot)) : q.holds n x := by
  have link : linked x := h.imp (fun m a => by
    rw [a]; exact ⟨fun b => b,fun _ b => False.elim b⟩)
  have b (s) : limits s x := h.imp (fun m a j _ => by unfold off; rw [a]; exact fun _ c => c)
  have f : full.holds n x := ⟨link,start,b _⟩
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨_,_,rfl⟩
  · exact ⟨link,h.imp fun m a => ⟨[],by simp [count],fun i z => False.elim (z (a _))⟩⟩
  · trivial
  exact ⟨f,b _⟩

theorem childSafe {σ r} (h : rel (tests r₀ y i) (handlerTy r₀ (var 0)) (ext 0 (Answer r₀ q) σ)
    (some q) n r) (k) : Safe r₀ q n (Sparse.child k r) :=
  h _ (here _) n (stay _) _ _ (project y i q k) _ (here _) n (stay _)
    _ (Sparse.selSound q (k+1)) (selPass _ _ _) _ (here _) n (stay _)
    zero (zeroSound _) (bottom _ _ _ _ _) _ (here _) n (stay _) zero (zeroSound _) trivial


theorem nested {σ r} (e : i ∈ privateTags) (v : big r₀ y (fixed i) q) (d : q ≠ top)
    (c : sound (some q) r) (h : rel (tests r₀ y i) (handlerTy r₀ (var 0)) (ext 0 (Answer r₀ q) σ)
      (some q) n r) :
    Safe r₀ q n (app (app (lift (Sparse.P i)) (tag (const i))) r) := by
  obtain ⟨k,_,a⟩ := c.2
  refine ⟨?_,fun _ => ⟨zero,fun _ _ _ _ => cb,fun _ _ {_} _ => Tags.constFin _,
    fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩,⟨start,always ?_⟩,liveZero _ _⟩⟩
  · intro m u b l g o
    have p := childSafe h k
    have f : Safe r₀ q m (Sparse.child k r) :=
      (Answer r₀ q).mono (here (some q)) u p
    obtain ⟨s,t,x,z,j⟩ := missing e v d f g o k
    apply quiet e v
    apply j.imp
    rintro w off (_|i')
    · change ap (ap (pair w i) (code i)) (r (w,none) (b (w,none)) (l w)) = bot
      rw [Sparse.run _ _ _ (c.1 _ _ _)]
      apply empty
      intro _ hit
      apply False.elim
      apply off
      unfold Transfer.run Sparse.child Sparse.panel
      rw [a _ _ _ _ _ (fun _ _ => rfl) (old _ _ _ _)]
      have p1 : replace (l w) k (s w) (t w) k = s w := by simp [replace,put]
      have p2 : replace (l w) k (s w) (t w) (k+1) = t w := by simp [replace,put]
      rw [p1,p2]
      exact hit.2 _ (x w) _ (z w)
    change ap (ap bot _) _ = bot
    rw [Tags.apBot,Tags.apBot]
  intro m j _ b l _
  change Rows.Below (ap (ap bot _) _) bot
  rw [Tags.apBot,Tags.apBot]; exact Rows.same _

theorem misses {a v σ} (d : a ≠ i) (n) :
    rel (tests r₀ y i) (Ty.arr (handlerTy r₀ (var 0)) (var 0)) σ v n (app (lift (Sparse.P i)) (tag (const a))) := by
  intro w _ m _ r c _
  have z : app (app (lift (Sparse.P i)) (tag (const a))) r = zero := by
    funext j b l
    exact congrFun (offTag d (fun j => r j b l) (fun j => c.1 j b l)) j
  rw [z]; exact bottom _ _ _ _ _

theorem probePass (e : i ∈ privateTags) (σ n) :
    rel (tests r₀ y i) (carrier r₀) σ none n (lift (Sparse.P i)) := by
  intro v _ m _ t p a
  cases v with
  | none =>
    obtain ⟨b,rfl,h,_⟩ := a
    exact misses h _
  | some q =>
    rcases a with ⟨b,rfl,h,_⟩|⟨rfl,rfl,g,d⟩|⟨k,rfl,rfl⟩
    · exact misses h _
    · intro l u n _ r c h
      have f := leaf u; subst l
      exact nested e g d c h
    exact fun _ _ _ _ _ _ _ => trivial

end F17.OffSpine.Arity
