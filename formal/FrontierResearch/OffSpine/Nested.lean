import FrontierResearch.OffSpine.Input

namespace F17.OffSpine.Transfer
open Pure.Model Arrays
open Diagonal (code key other)
open Tags (bot cb cp ap)
open Pairs (P big covers word ask)
open Ty (var)

variable {y : Row} {i : Ty} {q : Can} {n : Stage}

theorem zeroSound (w) : sound w zero := raised (fun _ => cb) w

def selector (k : Nat) : F := fun _ _ l => Pairs.choose (l k)
theorem selSound (q k) : sound (some q) (selector k) :=
  ⟨fun _ _ _ => Pairs.cc _,k+1,by simp,fun _ _ _ _ _ _ h =>
    congrArg Pairs.choose (h _ (Nat.lt_succ_self _))⟩

theorem selPass (k n σ) : rel (policy y i) (J (var 0)) σ (some q) n (selector k) := by
  intro r e m _ t p _ v f l _ h c b w d u g x cx _
  have eq := leaf e; subst r
  have eq := leaf f; subst v
  have eq := leaf d; subst w
  let z : F := fun _ _ a => Pairs.readAt (a k)
  have cz : sound (some q) z :=
    ⟨fun _ _ _ => Pairs.rc _,k+1,by simp,fun _ _ _ _ _ _ s =>
      congrArg Pairs.readAt (s _ (Nat.lt_succ_self _))⟩
  have matchZ : app (app (app (selector k) (tag t)) h) x = app h z := by
    funext j a l
    exact Pairs.chooseAt _ _ (c.1 j a l) (cx.1 j a l)
  rw [matchZ]
  apply b _ (here _) _ g z cz
  intro v e r _ s cs hs
  have eq := leaf e; subst v
  have matchS : app z s = app (app s (tag (letter k))) zero := by
    funext j a l
    exact Tags.eval (Pairs.rf _) (cs.1 j a l)
  rw [matchS]
  exact hs _ (here _) _ (stay _) _ _ (project _ _ _ k)
    _ (here _) _ (stay _) zero (zeroSound _) trivial

def replace (l : Labels) (k : Nat) (a c : Ty) := put (put l k a) (k+1) c

theorem old (l k a c) : sameTo k (replace l k a c) l := by
  intro b h; simp [replace,put,Nat.ne_of_lt h,Nat.ne_of_lt (Nat.lt_succ_of_lt h)]

theorem changeAt {l r : Labels} {j} (h : l j = r j) (k a c) :
    replace l k a c j = replace r k a c j := by
  simp [replace,put,h]

def pairBound (k : Nat) (x : F) : F
  | (m,none), e, l => fun _ => covers m (fun a c => x (m,none) e (replace l k a c))
  | (_,some _), _, _ => bot

theorem pairBoundClosed (k x) : closed (pairBound k x) := by
  rintro ⟨m,_|j⟩ e l _
  · exact fun _ _ _ h => h
  exact cb

theorem pairBoundFin {x} (p : smooth x) (k) : smooth (pairBound k x) := by
  rintro ⟨m,_|j⟩ l f h z u
  · exact Joins.every (keys m) (fun a y => ∀ c ∈ keys m,
      x (m,none) (f y) (replace l k a c) (key (word a c)))
      (fun a => Joins.every (keys m) (fun c y =>
        x (m,none) (f y) (replace l k a c) (key (word a c))) (fun _ => p _ _ h z _))
  exact Tags.constFin bot z u

theorem pairBoundOne {x} (p : single x) (k) : single (pairBound k x) := by
  obtain ⟨t,d⟩ := p
  refine ⟨t,?_⟩
  rintro ⟨m,_|j⟩ e l r h
  · have a : (fun a c => x (m,none) e (replace l k a c)) =
        (fun a c => x (m,none) e (replace r k a c)) :=
      funext fun a => funext fun c => d _ _ _ _ (changeAt h _ _ _)
    simp only [pairBound]; rw [a]
  rfl

theorem outside (e : i ∈ privateTags) (v : big y (fixed i) q) (d : q ≠ top)
    {x} (h : q.holds n x) : full.holds n x := by
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨_,_,rfl⟩
  · exact h
  · contradiction
  exact h.1

theorem quiet (e : i ∈ privateTags) (v : big y (fixed i) q) {x}
    (h : Soon (fun m => ∀ j, x (m,j) = bot)) : q.holds n x := by
  have link : linked x := h.imp (fun m a => by
    rw [a]; exact ⟨fun b => b,fun _ b => False.elim b⟩)
  have b (s) : limits s x := h.imp (fun m a j _ => by unfold off; rw [a]; exact fun _ c => c)
  have f : full.holds n x := ⟨link,start,b _⟩
  rcases v.2.2.2 i e rfl with rfl|rfl|⟨_,_,rfl⟩
  · exact f
  · trivial
  exact ⟨f,b _⟩

theorem pairBoundQuiet {x} (e : i ∈ privateTags) (v : big y (fixed i) q) (d : q ≠ top)
    (p : single x) (u : live q n x) (k) {b l} (g : envOK q n b) (h : tagsOK l) :
    Soon (fun m => ∀ j, run (pairBound k x) b l (m,j) = bot) := by
  let O := other N
  let r := fun m => replace (l m) k O O
  have ok : tagsOK r := by
    intro m a
    have c : O ∈ keys m := by simp [O,keys]
    unfold r replace put; split
    · exact c
    split
    · exact c
    exact h m a
  let f := fun m a c => x (m,none) (b (m,none)) (replace (l m) k a c)
  have fail : Soon (fun m => ¬ covers m (f m)) := by
    apply Pairs.thin (outside e v d (u _ (stay _) _ _ g ok))
    obtain ⟨j,t⟩ := p
    intro m
    by_cases z : j = k
    · right
      intro c _
      have eq : f m O c = run x b r (m,none) := by
        apply t; simp [r,O,replace,put,z]
      rw [eq]; exact Rows.same _
    left
    intro a _
    have eq : f m a O = run x b r (m,none) := by
      apply t; simp [r,O,replace,put,z]
    rw [eq]; exact Rows.same _
  apply fail.imp
  rintro m a (_|j)
  · funext t; exact propext ⟨fun z => False.elim (a z),fun z => False.elim z⟩
  rfl

def child (k : Nat) (r : F) : F := fun j b l => ask (r j b l) (l k) (l (k+1))

theorem childSafe {σ r} (h : rel (policy y i) (V (var 0)) (ext 0 (B q) σ)
    (some q) n r) (k) : safe q n (child k r) :=
  h _ (here _) n (stay _) _ _ (project y i q k) _ (here _) n (stay _)
    _ (selSound q (k+1)) (selPass _ _ _) _ (here _) n (stay _)
    zero (zeroSound _) (bottom _ _ _ _ _) _ (here _) n (stay _) zero (zeroSound _) trivial

theorem majorize {k r x} (a : Uses k r) (c : sound (some q) r)
    (p : below (child k r) x) :
    below (app (app (lift (Pairs.P i)) (tag (const i))) r) (pairBound k x) := by
  rintro ⟨m,_|j⟩ e l g
  · change Rows.Below (ap (ap (Pairs.pair m i) (code i)) (r (m,none) e l)) _
    rw [Pairs.run _ _ _ (c.1 _ _ _)]
    intro _ u b w d z
    have y := p (m,none) e (replace l k b d) g
    unfold child at y
    rw [a _ _ _ _ _ (fun _ _ => rfl) (old _ _ _ _)] at y
    have p1 : replace l k b d k = b := by simp [replace,put]
    have p2 : replace l k b d (k+1) = d := by simp [replace,put]
    rw [p1,p2] at y
    exact y _ (u.2 _ w _ z)
  change Rows.Below (ap (ap bot _) _) bot
  rw [Tags.apBot,Tags.apBot]; exact Rows.same _

theorem nested {σ r} (e : i ∈ privateTags) (v : big y (fixed i) q) (d : q ≠ top)
    (c : sound (some q) r)
    (h : rel (policy y i) (V (var 0)) (ext 0 (B q) σ) (some q) n r) :
    safe q n (app (app (lift (Pairs.P i)) (tag (const i))) r) := by
  obtain ⟨k,_,a⟩ := c.2
  obtain ⟨_,x,u⟩ := childSafe h k
  have j := majorize (i := i) a c u.le
  have s (m) (g : n ≤ m) (b l) (c : envOK q m b) (o : tagsOK l) :=
    pairBoundQuiet e v d u.one (n := m) (fun _ h => u.ok _ (move g h)) k c o
  refine ⟨?_,pairBound k x,pairBoundClosed _ _,pairBoundFin u.fin _,pairBoundOne u.one _,j,?_⟩
  · intro m g b l h o
    apply quiet e v
    apply (s m g b l h o).imp
    intro z p t
    have a := j (z,t) (b (z,t)) (l z) (h.1 _)
    unfold run at p
    rw [p t] at a
    funext w; exact propext ⟨a w,fun u => False.elim u⟩
  exact fun m g b l h o => quiet e v (s m g b l h o)

theorem misses {a v σ} (d : a ≠ i) (n) :
    rel (policy y i) (Ty.arr (V (var 0)) (var 0)) σ v n (app (lift (Pairs.P i)) (tag (const a))) := by
  intro w _ m _ r c _
  have z : app (app (lift (Pairs.P i)) (tag (const a))) r = zero := by
    funext j b l
    exact congrFun (Pairs.offTag d (fun j => r j b l) (fun j => c.1 j b l)) j
  rw [z]; exact bottom _ _ _ _ _

theorem probePass (e : i ∈ privateTags) (σ n) :
    rel (policy y i) N σ none n (lift (Pairs.P i)) := by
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

end F17.OffSpine.Transfer
