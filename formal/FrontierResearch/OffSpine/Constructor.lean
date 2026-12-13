import FrontierResearch.Arrays.Bands
import FrontierResearch.Rows.Probe
import FrontierResearch.Joins.Observe

/-! A typed constructor failing transfer for one off-spine choice.
See notes/off-spine.md. The typing is for the unmarked term. The policy
tests use its marked denotation at bottom. No new rules or equations. -/
namespace F17.OffSpine
open Ty (var arr all)

def S (b : Ty) := all (arr (var 0) (b.liftAt 0))
def H (b : Ty) := arr (arr (S b) b) b
def J (x : Ty) := all (arr (H (var 0)) (arr (x.liftAt 0) (var 0)))
def V (d : Ty) := all (arr (J (var 0))
  (arr (arr (var 0) (d.liftAt 0)) (arr (var 0) (d.liftAt 0))))
def N := all (arr (V (var 0)) (var 0))

/-- In context x:N, h:H(B), the handler at B reads the supplied letter A. -/
def reader : Tm := .gen (.lam (J (var 0)) (.lam (arr (var 0) (var 1))
  (.lam (var 0) (.app (.var 4) (.lam (S (var 1))
    (.app (.inst (.var 0) (var 0)) (.var 1)))))))

def query : Tm := .gen (.lam (H (var 0)) (.lam N
  (.app (.inst (.var 0) (var 0)) reader)))

def constructor : Tm := .lam N (.gen (.lam (V (var 0))
  (.app (.app (.app (.inst (.var 0) N) query)
    (.lam N (.app (.inst (.var 0) (var 0)) (.var 1)))) (.var 1))))

private theorem ok (n) : Ty.ok n N := by
  simp [N,V,J,H,S,Ty.ok,Ty.liftAt]

private theorem reads {n Γ} :
    Has (n+1) (N :: H (var 0) :: Γ) reader (V (var 0)) := by
  refine Has.gen (Has.lam ?_ (Has.lam ?_ (Has.lam ?_ ?_)))
  · simp [J,H,S,Ty.ok,Ty.liftAt]
  · simp [Ty.ok]
  · simp [Ty.ok]
  refine Has.app (a := arr (S (var 1)) (var 1)) (Has.var rfl) (Has.lam ?_ ?_)
  · simp [S,Ty.ok,Ty.liftAt]
  exact Has.app (Has.inst (b := arr (var 0) (var 2)) (Has.var rfl)
    (by simp [Ty.ok])) (Has.var rfl)

theorem queryTyped {n Γ} : Has n Γ query (J N) := by
  refine Has.gen (Has.lam ?_ (Has.lam (ok _) ?_))
  · simp [H,S,Ty.ok,Ty.liftAt]
  exact Has.app (Has.inst (b := arr (V (var 0)) (var 0)) (Has.var rfl)
    (by simp [Ty.ok])) reads

theorem typed : Has 0 [] constructor (arr N N) := by
  refine Has.lam (ok _) (Has.gen (Has.lam ?_ ?_))
  · simp [V,J,H,S,Ty.ok,Ty.liftAt]
  have hv : Has 1 [V (var 0), N] (.var 0) (V (var 0)) := Has.var rfl
  have inst : Has 1 [V (var 0), N] (.inst (.var 0) N)
      (arr (J N) (arr (arr N (var 0)) (arr N (var 0)))) := Has.inst hv (ok _)
  refine Has.app (Has.app (Has.app inst queryTyped) (Has.lam (ok _) ?_)) (Has.var rfl)
  exact Has.app (Has.inst (b := arr (V (var 0)) (var 0)) (Has.var rfl)
    (by simp [Ty.ok])) (Has.var rfl)

open Pure.Model Arrays
open Diagonal (code key hit vv val finVal closedVal other raw answer)
open Tags (bot cb cp ap absD closedAp closedAbs eval finAp constFin)
open Tags.Boundary (finId)
open Finite (mark words joinCode)

/-- Erase the domain of H₀, retaining one ordinary slot. -/
def shape : List Rows.Path := [.arg .stop]
def probe (k : Lists) (i : Ty) : Row :=
  fun j => Rows.solo (Rows.probe shape (words (k j.1) 1) i) j.2
theorem probeGood (k i) : good (probe k i) :=
  fun _ => Rows.soloGood (Rows.probeClosed _ _ _) _

def emit (j : Rows.Slot) (a : D) := Rows.component j (Finite.cons a (code vv))
theorem emitFin (j) : Tags.Fin (emit j) :=
  Rows.componentFin _ (Finite.consFin finId (constFin _))
def letters (j : Rows.Slot) := absD (fun a => absD (fun _ => emit j a))
theorem outer (j) : Tags.Fin (fun a => absD (fun _ => emit j a)) :=
  fun x a => emitFin j x (cod a)
theorem goodLetters (j) : Closed (letters j) := by
  refine closedAbs (outer j) (fun a _ => closedAbs (constFin _) (fun _ _ => ?_))
  cases j with
  | none => exact Finite.consClosed _ _
  | some => exact fun _ _ _ h => h

def input (j : Rows.Slot) := absD (fun g => ap g (letters j))

theorem runInput (j) {g} (h : Closed g) : ap (input j) g = ap g (letters j) :=
  eval (finAp finId (constFin _)) h

theorem goodInput (j) : Closed (input j) :=
  closedAbs (finAp finId (constFin _)) (fun _ h => closedAp h _)

theorem letterAt (j a) {x} (h : Closed x) :
    ap (ap (letters j) (code a)) x = Rows.paint (.arr a vv) j := by
  rw [letters,eval (outer j) (show Closed (code a) from cp _),eval (constFin _) h,emit,joinCode]
  exact congrFun (Rows.color _) j

theorem inputPass {W : Policy} {n σ} :
    holds W (H (var 0)) (extendAt 0 full σ) n (fun j => input j.2) := by
  intro r _ g c u
  have e : act (fun j => input j.2) g = act g (fun j => letters j.2) :=
    funext fun j => runInput _ (c j)
  rw [e]
  apply u r (stay _) (fun j => letters j.2) (fun j => goodLetters j.2)
  intro m _ t _ _ _ l _ x h _
  have z : act (act (fun j => letters j.2) (markTag t)) x =
      fun j => Rows.paint (.arr (t j.1) vv) j.2 := funext fun j => letterAt _ _ (h j)
  rw [z]
  change full.holds l _
  let s : Letters := fun m => Ty.arr (t m) vv
  let b : Stage := ⟨fun m => [s m],1,fun _ => by simp⟩
  refine ⟨always (fun m => ⟨Rows.low (x := Rows.paint (s m)) (.inr ⟨_,rfl⟩),?_⟩),b,always ?_⟩
  · intro i v
    have a := (hit (s m) i).mp v
    subst i
    change Rows.paint (s m) (some (s m)) _
    simp only [Rows.paint,if_true]; exact Ent.refl
  · intro m i v a
    have h : i ≠ s m := by simpa [b] using v
    change ¬Rows.paint (s m) (some i) a
    simp only [Rows.paint,if_neg h]; exact fun h => h

theorem betaL {a b ξ ρ x} (h : Closed x) :
    ap (val (.lam a b) ξ ρ) x = val b ξ (push x ρ) :=
  eval (finVal _ (Tags.fixed _) (Tags.change _)) h
theorem betaG {b ξ ρ x} (h : Closed x) :
    ap (val (.gen b) ξ ρ) x = val b (push x ξ) ρ :=
  eval (finVal _ (Tags.change _) (Tags.fixed _)) h

def test (k : Lists) (m : Nat) (i : Ty) (z : D) :=
  ap (ap (ap z (code i)) (input none)) (probe k i (m,none)) .ground

/-- Every probe request is answered by the letter supplied to the reader. -/
theorem detects (k m i ξ ρ) (c : Valid ξ) (d : Valid ρ) :
    test k m i (val (mark N query) ξ ρ) := by
  have ci : Closed (code i) := cp _
  have p := probeGood k i (m,none)
  let env := push (probe k i (m,none)) (push (input none) ρ)
  let r := val (mark N reader) (push (code i) ξ) env
  have cr : Closed r := closedVal _ (c.pushD ci) ((d.pushD (goodInput _)).pushD p)
  unfold test query
  rw [mark,betaG ci,mark,betaL (goodInput _),mark,betaL p]
  change ap (ap (Rows.probe shape (words (k m) 1) i) (code i)) r .ground
  rw [Rows.probe,eval (Rows.first _ _ _) ci,eval (Rows.second _ _ _ _) cr]
  refine ⟨Ent.refl,?_⟩
  intro s u
  obtain ⟨a,_,t,v,rfl⟩ := Finite.step.mp u
  simp [words] at v
  subst t
  have ca : Closed (code a) := cp _
  rw [Rows.ask]
  unfold r reader
  rw [mark,betaG ca,mark,betaL (Rows.selectClosed _ _),mark,betaL cb,mark,betaL cb]
  let f := absD (fun x => ap (ap x (code a)) bot)
  have cf : Closed f := closedAbs (finAp (finAp finId (constFin _)) (constFin _))
    (fun _ h => closedAp (closedAp h _) _)
  change ap (input none) f (key (.arr a vv))
  rw [runInput _ cf]
  unfold f
  rw [eval (finAp (finAp finId (constFin _)) (constFin _)) (goodLetters _),letterAt _ _ cb]
  exact Ent.refl

def obs (k : Lists) (ts : List Ty) (m : Nat) : Joins.Observation where
  test z := ∀ i ∈ ts, test k m i z
  finite := by
    intro f h x
    exact Joins.every ts (fun i y => test k m i (f y)) (fun _ =>
      finAp (finAp (finAp h (constFin _)) (constFin _)) (constFin _) x .ground)

def w := Diagonal.start N (mark N constructor)
theorem cw : Closed w := closedAp (Diagonal.closedRaw _ _) _

def trees : Can where
  holds _ x := Soon (fun m => answer.holds (x (m,none)))
  base _ := always (fun _ => answer.base)
  later _ h := h

def handler (k : Lists) (ts : List Ty) : Row := fun j => (obs k ts j.1).step N w
theorem ch (k ts) : good (handler k ts) := fun _ => Joins.Observation.closed _ _ _

/-- The only facts needed about the large policy. -/
structure Tests (W : Policy) (k : Lists) (ts : List Ty) : Prop where
  free : W (fixed (other N)) trees
  privateAt : ∀ i ∈ ts, i.ok 0 ∧ W (fixed i) full
  split : ∀ t q, W t q → q.holds start (diag w) ∨
    (∃ i ∈ ts, q.holds start (probe k i)) ∨ Soon (fun m => t m ≠ N)

variable {W : Policy} {k : Lists} {ts : List Ty}

theorem passes (a : Tests W k ts) (n) :
    holds W (V (var 0)) (extendAt 0 trees initial) n (handler k ts) := by
  intro r _ t _ q v s _ z cz hz l sl u cu hu b lb x cx _
  let fire : Nat → Prop := fun m => code (t m) (key N) ∧ (obs k ts m).test (z (m,none))
  have cases' : q.holds start (diag w) ∨ Soon (fun m => ¬ fire m) := by
    rcases a.split _ _ v with h|⟨i,e,h⟩|h
    · exact .inl h
    · obtain ⟨o,d⟩ := a.privateAt i e
      have g := hz s (stay _) (fixed i) (fun _ => o) full d s (stay _)
        (fun j => input j.2) (fun _ => goodInput _) inputPass
        s (stay _) (probe k i) (probeGood k i) (q.later (beginAt _) h)
      exact .inr ((show full.holds s _ from g).1.imp fun m y p => y.1 (p.2 i e))
    · exact .inr (h.imp fun m y p => y ((hit _ _).mp p.1))
  change Soon (fun m => answer.holds
    (ap (ap (ap (ap ((obs k ts m).step N w) (code (t m))) (z (m,none)))
      (u (m,none))) (x (m,none))))
  have run (m : Nat) := (obs k ts m).invoke N w (show Closed (code (t m)) from cp _)
    (cz (m,none)) (cu (m,none)) (cx (m,none))
  rcases cases' with h|h
  · have j := hu l (stay _) (diag w) (fun _ => cw) (q.later (beginAt _) h)
    apply (show Soon (fun m => answer.holds (ap (u (m,none)) w)) from j).imp
    intro m g
    rw [run]
    by_cases f : fire m
    · rw [Joins.Observation.success _ f]; exact Diagonal.builds g
    rw [Joins.Observation.silent _ f]; exact answer.base
  apply h.imp
  intro m f
  rw [run,Joins.Observation.silent _ f]; exact answer.base

def result (k ts m) := ap (ap w (code (other N))) ((obs k ts m).step N w)

/-- The constructor sends the handler back to its own value at bottom. -/
theorem cycle (k ts m) : result k ts m = Diagonal.grow (result k ts m) := by
  let v := (obs k ts m).step N w
  have cv : Closed v := Joins.Observation.closed _ _ _
  let ξ := push (code (other N)) (Diagonal.coded (Diagonal.base N))
  let ρ := push v (push bot Stream.Raw.empty)
  have co : Closed (code (other N)) := cp _
  have gx : Valid ξ := (Diagonal.valid _).pushD co
  have gr : Valid ρ := (Stream.Raw.valid.pushD cb).pushD cv
  let z := val (mark N query) ξ ρ
  have cz : Closed z := closedVal _ gx gr
  let u := absD (fun x => ap (ap x (code (other N))) v)
  have fu : Tags.Fin (fun x => ap (ap x (code (other N))) v) :=
    finAp (finAp finId (constFin _)) (constFin _)
  have cu : Closed u := closedAbs fu (fun _ h => closedAp (closedAp h _) _)
  have hn : Diagonal.tag (Finite.pick N N) ξ = code N := by
    have e : Diagonal.legal (Diagonal.extend (other N) (Diagonal.base N)) := by
      intro i; cases i
      · exact (Diagonal.differs N).1
      · exact (Diagonal.differs N).1
    unfold ξ
    rw [Finite.same,Diagonal.envEq,Diagonal.packed e,Diagonal.literal (ok 0)]
  have call : result k ts m = ap (ap (ap (ap v (code N)) z) u) bot := by
    change ap (ap w (code (other N))) v = _
    unfold w Diagonal.start raw constructor
    rw [mark,betaL cb,mark,betaG co,mark,betaL cv]
    conv => rhs; rw [← hn]
    rfl
  have gate : code N (key N) ∧ (obs k ts m).test z :=
    ⟨Ent.refl,fun i _ => detects k m i ξ ρ gx gr⟩
  conv => lhs; rw [call]
  change ap (ap (ap (ap ((obs k ts m).step N w) (code N)) z) u) bot = _
  rw [(obs k ts m).invoke N w (show Closed (code N) from cp _) cz cu cb,
    Joins.Observation.success _ gate]
  exact congrArg Diagonal.grow (eval fu cw)

theorem rejects (a : Tests W k ts) (n) : ¬holds W N initial n (diag w) := by
  intro h
  have q := h n (stay _) (fixed (other N)) (fun _ => (Diagonal.differs N).1)
    trees a.free n (stay _) (handler k ts) (ch _ _) (passes a n)
  obtain ⟨m,g⟩ := (show Soon (fun m => answer.holds (result k ts m)) from q)
  exact Diagonal.noFix (g m (Nat.le_refl _)) (cycle k ts m)

def onlyBot : Can where
  holds _ x := x = diag bot
  base _ := rfl
  later _ h := h

/-- One extra candidate at N suffices to reject the separating handler. -/
theorem extra (a : W (fixed N) onlyBot) (k ts n) :
    ¬holds W (V (var 0)) (extendAt 0 trees initial) n (handler k ts) := by
  intro hv
  let z := raw N (mark N query)
  have cz : Closed z := Diagonal.closedRaw _ _
  let u : Row := fun j => absD (fun x => ap (ap x (code (other N))) (handler k ts j))
  have fu (j) : Tags.Fin (fun x => ap (ap x (code (other N))) (handler k ts j)) :=
    finAp (finAp finId (constFin _)) (constFin _)
  have cu : good u := fun j => closedAbs (fu j) (fun _ g => closedAp (closedAp g _) _)
  have q := hv n (stay _) (fixed N) (fun _ => ok _) onlyBot a
    n (stay _) (diag z) (fun _ => cz) (by
      intro b _ i _ r _ l _ f cf _ m _ x _ hx
      change x = diag bot at hx
      subst x
      have e : act (act (act (diag z) (markTag i)) f) (diag bot) = diag bot := by
        funext j
        change ap (ap (ap z (code (i j.1))) (f j)) bot = bot
        unfold z raw query
        rw [mark,betaG (show Closed (code (i j.1)) from cp _),mark,betaL (cf j),mark,betaL cb]
        rw [mark,val,mark,val,mark,val]
        change ap (ap bot _) _ = bot
        rw [Tags.apBot,Tags.apBot]
      rw [e]; exact r.base _)
    n (stay _) u cu (by
      intro l _ y _ hy
      change y = diag bot at hy
      subst y
      have e : act u (diag bot) = diag bot := by
        funext j
        change ap (absD _) bot = bot
        rw [eval (fu j) cb,Tags.apBot,Tags.apBot]
      rw [e]; exact trees.base _)
    n (stay _) (diag bot) (fun _ => cb) (onlyBot.base _)
  change Soon (fun m => answer.holds (ap (ap (ap (ap ((obs k ts m).step N w)
    (code N)) z) (u (m,none))) bot)) at q
  obtain ⟨m,h⟩ := q
  have b := h m (Nat.le_refl _)
  dsimp only at b
  have g : code N (key N) ∧ (obs k ts m).test z :=
    ⟨Ent.refl,fun i _ => detects k m i _ _ (Diagonal.valid _) Stream.Raw.valid⟩
  rw [(obs k ts m).invoke N w (show Closed (code N) from cp _) cz (cu _) cb,
    Joins.Observation.success _ g] at b
  have e : ap (u (m,none)) w = result k ts m := eval (fu _) cw
  rw [e,← cycle] at b
  exact Diagonal.noFix b (cycle k ts m)

/- Specialize Arrays.Policy to the extra ordinary slot, which is outside
Arrays.Path. No change to the allowed tags or candidate options. -/
def keys : Lists := fun m => N :: other N :: Probes.supply 1 (m+1)
def privateTags := Probes.supply 1 1
def reduced (q : Can) := q = top ∨ ∃ b, Rate 0 b ∧ q = band b
def large : Policy := fun t q =>
  (∀ m, t m ∈ keys m) ∧ (q = top ∨ ∃ r, t = fixed r) ∧
  (t = fixed N → q.holds start (diag w) ∨ ∃ i ∈ privateTags, q.holds start (probe keys i)) ∧
  (∀ i ∈ privateTags, t = fixed i → q = full ∨ reduced q)
def small (i : Ty) : Policy := fun t q => large t q ∧ (t = fixed i → reduced q)

theorem fresh {m i} (v : i ∈ Probes.supply 1 m) :
    i.ok 0 ∧ i ≠ N ∧ i ≠ other N := by
  obtain ⟨o,_,b⟩ := Probes.fresh v
  refine ⟨o,?_,?_⟩ <;> intro h <;> subst i <;>
    simp [Probes.width,N,Diagonal.other,vv] at b

theorem sameTag {i j} (h : fixed i = fixed j) : i = j := congrFun h 0

theorem free (q) : large (fixed (other N)) q :=
  ⟨fun m => by simp [fixed,keys],.inr ⟨_,rfl⟩,
    fun e => False.elim ((Diagonal.differs N).2 (sameTag e)),
    fun _ v e => False.elim ((fresh v).2.2 (sameTag e.symm))⟩

theorem actual : Tests large keys privateTags := by
  refine ⟨free _,?_,?_⟩
  · intro i h
    refine ⟨(fresh h).1,?_,.inr ⟨_,rfl⟩,fun e => False.elim ((fresh h).2.1 (sameTag e)),
      fun _ _ _ => .inl rfl⟩
    obtain ⟨j,e,rfl⟩ := List.mem_map.mp h
    intro m
    apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr (by have := List.mem_range.mp e; omega),rfl⟩
  · intro t q h
    rcases h.2.1 with rfl|⟨a,rfl⟩
    · exact .inl trivial
    by_cases e : a = N
    · subst a; exact (h.2.2.1 rfl).imp_right Or.inl
    exact .inr (.inr (always (fun _ => e)))

theorem allTags (i t) (h : ∀ m, t m ∈ keys m) :
    validTag t ∧ small i t top := by
  refine ⟨?_,⟨h,.inl rfl,fun _ => .inl trivial,fun _ _ _ => .inr (.inl rfl)⟩,
    fun _ => .inl rfl⟩
  intro m
  rcases List.mem_cons.mp (h m) with e|v
  · rw [e]; exact ok _
  rcases List.mem_cons.mp v with e|v
  · rw [e]; exact (Diagonal.differs N).1
  exact (fresh v).1

theorem missing {b n} (h : Rate 0 b) :
    ∃ t : Letters, (∀ m, t m ∈ keys m) ∧
      Soon (fun m => Ty.arr (t m) vv ∉ plus b (Stage.sets n) m) := by
  have d (m) : (keys m).Nodup := by
    have a : N ∉ Probes.supply 1 (m+1) := fun v => (fresh v).2.1 rfl
    have g : other N ∉ Probes.supply 1 (m+1) := fun v => (fresh v).2.2 rfl
    exact List.nodup_cons.mpr ⟨by simp [Ne.symm (Diagonal.differs N).2,a],
      List.nodup_cons.mpr ⟨g,Probes.distinct _ _⟩⟩
  obtain ⟨r,g⟩ := (h.add n.cost).spare d (fun m => by simp [keys,size,Probes.size])
  have pick (m) : ∃ a ∈ keys m, r ≤ m → Ty.arr a vv ∉ plus b n.sets m := by
    by_cases e : r ≤ m
    · obtain ⟨s,u,v⟩ := g m e
      obtain ⟨a,p,t,z,rfl⟩ := Finite.step.mp u
      simp [words] at z; subst t; exact ⟨a,p,fun _ => v⟩
    exact ⟨N,by simp [keys],fun h => False.elim (e h)⟩
  exact ⟨fun m => Classical.choose (pick m),fun m => (Classical.choose_spec (pick m)).1,
    r,fun m e => (Classical.choose_spec (pick m)).2 e⟩

def sel := Rows.select shape vv
theorem selectPass (σ n) : holds W (J (var 0)) σ n (diag sel) := by
  intro r _ t _ q _ l _ h c g m e x d _
  have a : act (act (act (diag sel) (markTag t)) h) x = act h (diag bot) := by
    funext j
    change ap (ap (ap (Rows.select shape vv) (code (t j.1))) (h j)) (x j) = _
    rw [Rows.select,eval (constFin _) (show Closed (code (t j.1)) from cp _)]
    change ap (ap (absD (fun f => Rows.ignoreAll [] (ap f bot))) (h j)) (x j) = _
    rw [eval (Rows.ignoredFin [] (finAp finId (constFin bot))) (c j)]
    exact eval (constFin _) (d j)
  rw [a]
  exact g m e _ (fun _ => cb) (basic _ _ _ _)

theorem smallProbe (i n) : holds (small i) N initial n (probe keys i) := by
  intro r _ t _ q v l _ f c h
  rcases v.1.2.1 with rfl|⟨a,rfl⟩
  · trivial
  have silent (m j) : act (act (probe keys i) (markTag (fixed a))) f (m,some j) = bot :=
    (congrArg (fun y => ap y (f (m,some j))) (Tags.apBot (code a))).trans (Tags.apBot _)
  have run (m) : act (act (probe keys i) (markTag (fixed a))) f (m,none) =
      Rows.reply shape (words (keys m) 1) i (code a) (f (m,none)) := by
    change ap (ap (Rows.probe shape _ i) (code a)) (f (m,none)) = _
    rw [Rows.probe,eval (Rows.first _ _ _) (show Closed (code a) from cp _),
      eval (Rows.second _ _ _ _) (c _)]
  by_cases e : a = i
  · subst a
    rcases v.2 rfl with rfl|⟨b,y,rfl⟩
    · trivial
    obtain ⟨s,u,z⟩ := missing (n := l) y
    have g := h l (stay _) s (allTags i _ u).1 top (allTags i _ u).2
      l (stay _) (diag sel) (fun _ => Rows.selectClosed _ _) (selectPass _ _)
      l (stay _) (diag bot) (fun _ => cb) (basic _ _ _ _)
      l (stay _) (diag bot) (fun _ => cb) trivial
    have offMain := (z.and (invisible (show (band b).holds l _ from g))).imp
      (fun m p => p.2 _ p.1)
    have zero : Soon (fun m => act (act (probe keys i) (markTag (fixed i))) f (m,none) = bot) := by
      apply offMain.imp
      intro m p
      rw [run]
      funext a; apply propext
      have mem : Ty.arr (s m) vv ∈ words (keys m) 1 :=
        Finite.step.mpr ⟨_,u m,_,by simp [words],rfl⟩
      exact ⟨fun t => False.elim (p (t.2 _ mem)),fun t => False.elim t⟩
    have lim (b) : limits b (act (act (probe keys i) (markTag (fixed i))) f) :=
      always (fun m j _ a => by rw [silent]; exact fun v => v)
    exact ⟨⟨zero.imp (fun m p => by rw [p]; exact ⟨fun v => v,fun _ v => False.elim v⟩),
      start,lim _⟩,lim _⟩
  have zero : act (act (probe keys i) (markTag (fixed a))) f = diag bot := by
    funext j
    rcases j with ⟨m,_|j⟩
    · rw [run]; funext x; apply propext
      exact ⟨fun t => False.elim (e ((hit a i).mp t.1)),fun t => False.elim t⟩
    exact silent _ _
  rw [zero]; exact q.base _

theorem smaller {i} (v : i ∈ privateTags) (n) : holds (small i) N initial n (diag w) := by
  have ready : Ready N (small i) := by
    refine ⟨fun q => ⟨free _,fun e => False.elim ((fresh v).2.2 (sameTag e.symm))⟩,
      ⟨⟨fun _ => by simp [fixed,keys],.inr ⟨_,rfl⟩,fun _ => .inr ⟨i,v,smallProbe i _⟩,
        fun _ h e => False.elim ((fresh h).2.1 (sameTag e.symm))⟩,
        fun e => False.elim ((fresh v).2.1 (sameTag e.symm))⟩⟩
  exact Arrays.typed (ok _) ready typed n (beginAt _) (diag bot) (fun _ => cb) (basic _ _ _ _)

theorem counterexample :
    Has 0 [] constructor (arr N N) ∧
    (∀ i ∈ privateTags, ∀ n, holds (small i) N initial n (diag w)) ∧
    (∀ n, ¬holds large N initial n (diag w)) :=
  ⟨typed,fun _ h => smaller h,rejects actual⟩

/-- W⁺ additionally permits every candidate at exactly the constant N tag. -/
def plusPolicy : Policy := fun t q => large t q ∨ t = fixed N

theorem comparison (n) :
    holds plusPolicy N initial n (diag w) ∧
    holds large (V (var 0)) (extendAt 0 trees initial) n (handler keys privateTags) ∧
    ¬holds plusPolicy (V (var 0)) (extendAt 0 trees initial) n (handler keys privateTags) := by
  have ready : Ready N plusPolicy := ⟨fun _ => .inl (free _),.inr rfl⟩
  exact ⟨Arrays.typed (ok _) ready typed n (beginAt _) (diag bot) (fun _ => cb) (basic _ _ _ _),
    passes actual n,extra (W := plusPolicy) (.inr rfl) _ _ _⟩

theorem missingOption : ¬large (fixed N) onlyBot :=
  fun h => extra h keys privateTags start (passes actual start)

end F17.OffSpine
