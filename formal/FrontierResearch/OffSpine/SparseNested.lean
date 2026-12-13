import FrontierResearch.OffSpine.SparseMissing

namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Diagonal (code key)
open Tags (cb bot ap)
open Branching (N2 V2 J2)
open Ty (var)

variable {y : Row} {i : Ty} {q : Can} {n : Stage}

def selector (k : Nat) : F := fun _ _ l => select (l k)
theorem selSound (q k) : sound (some q) (selector k) :=
  ⟨fun _ _ _ => cc _,k+1,by simp,fun _ _ _ _ _ _ h =>
    congrArg select (h _ (Nat.lt_succ_self _))⟩

theorem selPass (k n σ) : rel (tests y i) (J2 (var 0)) σ (some q) n (selector k) := by
  intro r e m _ t p _ v f l _ h c b w d u g z cz _ w2 e2 l2 d2 x cx _
  have eq := leaf e; subst r
  have eq := leaf f; subst v
  have eq := leaf d; subst w
  have ee := leaf e2; subst w2
  let z0 : F := fun _ _ a => Pairs.readAt (a k)
  have cz0 : sound (some q) z0 :=
    ⟨fun _ _ _ => Pairs.rc _,k+1,by simp,fun _ _ _ _ _ _ s =>
      congrArg Pairs.readAt (s _ (Nat.lt_succ_self _))⟩
  have matchZ : app (app (app (app (selector k) (tag t)) h) z) x = app h z0 := by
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

theorem quiet (e : i ∈ privateTags) (v : big y (fixed i) q) {x}
    (h : Soon (fun m => ∀ j, x (m,j) = bot)) : q.holds n x := by
  have link : linked x := h.imp (fun m a => by
    rw [a]; exact ⟨fun b => b,fun _ b => False.elim b⟩)
  have b (s) : limits s x := h.imp (fun m a j _ => by unfold off; rw [a]; exact fun _ c => c)
  have f : full.holds n x := ⟨link,start,b _⟩
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨_,_,rfl⟩
  · exact ⟨link,h.imp fun m a i j z => False.elim (z (a _))⟩
  · trivial
  exact ⟨f,b _⟩

def child (k : Nat) (r : F) : F := fun j b l => ask (r j b l) (l k) (l (k+1))

theorem childSafe {σ r} (h : rel (tests y i) (V2 (var 0)) (ext 0 (Answer q) σ)
    (some q) n r) (k) : Safe q n (child k r) :=
  h _ (here _) n (stay _) _ _ (project y i q k) _ (here _) n (stay _)
    _ (selSound q (k+1)) (selPass _ _ _) _ (here _) n (stay _)
    zero (zeroSound _) (bottom _ _ _ _ _) _ (here _) n (stay _) zero (zeroSound _) trivial


theorem nested {σ r} (e : i ∈ privateTags) (v : big y (fixed i) q) (d : q ≠ top)
    (c : sound (some q) r) (h : rel (tests y i) (V2 (var 0)) (ext 0 (Answer q) σ)
      (some q) n r) :
    Safe q n (app (app (lift (P i)) (tag (const i))) r) := by
  obtain ⟨k,_,a⟩ := c.2
  refine ⟨?_,fun _ => ⟨zero,fun _ _ _ _ => cb,fun _ _ {_} _ => Tags.constFin _,
    fun _ => ⟨0,fun _ _ _ _ _ => rfl⟩,⟨start,always ?_⟩,liveZero _ _⟩⟩
  · intro m u b l g o
    have p := childSafe h k
    have f : Safe q m (child k r) :=
      (Answer q).mono (here (some q)) u p
    obtain ⟨s,t,x,z,j⟩ := missing e v d f g o k
    apply quiet e v
    apply j.imp
    rintro w off (_|i')
    · change ap (ap (pair w i) (code i)) (r (w,none) (b (w,none)) (l w)) = bot
      rw [run _ _ _ (c.1 _ _ _)]
      apply empty
      intro _ hit
      apply False.elim
      apply off
      unfold Transfer.run child panel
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

theorem offTag {a} (d : a ≠ i) (x : Row) (c : good x) :
    act (act (P i) (markTag (fixed a))) x = diag bot := by
  funext j
  rcases j with ⟨m,_|r⟩
  · change ap (ap (pair m i) (code a)) _ = bot
    rw [run _ _ _ (c _)]
    exact empty fun _ h => False.elim (d ((Diagonal.hit a i).mp h.1))
  change ap (ap bot _) _ = bot
  rw [Tags.apBot,Tags.apBot]

theorem misses {a v σ} (d : a ≠ i) (n) :
    rel (tests y i) (Ty.arr (V2 (var 0)) (var 0)) σ v n (app (lift (P i)) (tag (const a))) := by
  intro w _ m _ r c _
  have z : app (app (lift (P i)) (tag (const a))) r = zero := by
    funext j b l
    exact congrFun (offTag d (fun j => r j b l) (fun j => c.1 j b l)) j
  rw [z]; exact bottom _ _ _ _ _

theorem probePass (e : i ∈ privateTags) (σ n) :
    rel (tests y i) N2 σ none n (lift (P i)) := by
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

end F17.OffSpine.Sparse
