import FrontierResearch.Diagonal.Transfer
import FrontierResearch.Interaction.Live
import FrontierResearch.Instances.Variance

/-! Boolean reader descent in the tagged model. -/
namespace F17.Paths.Descent
open Pure.Model Tags Height F17.Stream
open Tags.Boundary (finId)

def B := Ty.all (.arr (.var 0) (.arr (.var 0) (.var 0)))
def F (t : Ty) := Ty.arr B t
def Rec (t : Ty) := Interaction.recursion t (F (.var 0))
def pass (t : Ty) := holds codes allTags t initial

def first := absD (fun _ => absD (fun x => absD (fun _ => x)))
theorem firstFin : Tags.Fin (fun x => absD (fun _ => x)) :=
  fun x a => finId x (cod a)
theorem firstClosed : Closed first :=
  closedAbs (constFin _) fun _ _ => closedAbs firstFin fun _ h =>
    closedAbs (constFin _) fun _ _ => h
theorem firstAt {t x y} (u : Closed t) (v : Closed x) (w : Closed y) :
    ap (ap (ap first t) x) y = x := by
  rw [first,eval (constFin _) u,eval firstFin v,eval (constFin _) w]
theorem firstPass (σ) : holds codes allTags B σ first := by
  intro i _ s x h a y k _
  rwa [firstAt (codes.valid i) h k]

def diag (x : D) := absD fun b => ap (ap (ap b bot) x) x
theorem inside (x) : Tags.Fin (fun b => ap (ap (ap b bot) x) x) :=
  finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)
theorem diagClosed (x) : Closed (diag x) :=
  closedAbs (inside x) fun _ h => closedAp (closedAp (closedAp h _) _) _
theorem diagFin : Tags.Fin diag :=
  fun x a => finAp (finAp (constFin (ap (hull (dom a)) bot)) finId) finId x (cod a)
theorem selected {x} (h : Closed x) : ap (diag x) first = x := by
  rw [diag,eval (inside _) firstClosed,firstAt cb h h]
theorem diagPass {t x} (h : Closed x) (m : pass t x) : pass (F t) (diag x) := by
  intro b k a
  rw [diag,eval (inside _) k]
  exact a 0 trivial ⟨pass t,basic _ _ _ _⟩ x h m x h m

def out (r p : D) := finish r (constP (ap p first))
def ask (r : D) := absD (out r)
def step := absD (fun _ => absD (fun _ => absD ask))
theorem outFin (r) : Tags.Fin (out r) :=
  Halving.packFin (constFin _) (branchFin (constFin _)
    (fun x a => finAp finId (constFin first) x (cod (cod a))))
theorem askFin : Tags.Fin ask :=
  fun x a => Halving.packFin (constFin Fibre.hi)
    (branchFin finId (constFin (constP (ap (hull (dom a)) first)))) x (cod a)
theorem stepClosed : Closed step :=
  closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs askFin fun _ h => closedAbs (outFin _) fun _ _ =>
      Halving.packClosed (cp _) (branchClosed h _)
theorem fire {t j r p} (ct : Closed t) (cj : Closed j) (cr : Closed r) (hp : Closed p) :
    ap (ap (ap (ap step t) j) r) p = out r p := by
  rw [step,eval (constFin _) ct,eval (constFin _) cj,eval askFin cr,ask,eval (outFin _) hp]

def observe (r : Tm) := ap (ap (Raw.value r) bot) step

theorem accessible {t r x} (hr : Has 0 [] r (Rec t)) (h : Closed x) (m : pass t x) :
    Acc (edge codes allTags) (ap (observe r) x) := by
  have typing := fundamental (z := codes) (W := allTags) (σ := initial) hr
    trivial Raw.valid Raw.valid (fun _ => ⟨0,trivial,rfl⟩) (by intro i u g; simp at g)
  apply typing 0 trivial (trees codes allTags) step stepClosed _ x h
  · rw [weaken]; exact m
  intro i _ s j cj _ u cu hu p hp a
  rw [fire (codes.valid i) cj cu hp]
  apply build
  intro k _ b hb
  rw [atBranch _ _ _ _ hb,constAt _ _ _ hb]
  exact hu _ (closedAp hp _) (a first firstClosed (firstPass _))

theorem compute {t c r p g} {result : D → D → D} (law : Algebra.Law t c r)
    (hp : Closed p) (hg : Closed g)
    (run : ∀ {u j k x}, Closed u → Closed j → Closed k → Closed x →
      ap (ap (ap (ap g u) j) k) x = result k x) :
    let f := ap (ap (Raw.value r) bot) g
    ap f (ap (Raw.value c) p) = result f p := by
  have eq := sound law (Raw.valid.pushD cb) ((Raw.valid.pushD hg).pushD hp)
  let ξ := push bot Raw.empty
  let ρ := push p (push g Raw.empty)
  have lift (m) : val (Algebra.under m) ξ ρ = Raw.value m := by
    unfold Algebra.under Raw.value ξ ρ
    rw [← insert_zero,← insert_zero,← insert_zero,upTm,upTm,upTy]
  have call : val (Algebra.foldAt r) ξ ρ = ap (ap (Raw.value r) bot) g := by
    simp only [Algebra.foldAt,val,lift]
    rfl
  let a := t.liftAt 0
  change ap (val (Algebra.foldAt r) ξ ρ) (ap (val (Algebra.under c) ξ ρ) p) =
    ap (ap (ap (ap g (tag a ξ)) (val (.inst ident a) ξ ρ))
      (val (Algebra.foldAt r) ξ ρ)) p at eq
  rw [call,lift] at eq
  exact eq.trans (run (closedTag a (Raw.valid.pushD cb))
    (closedVal _ (Raw.valid.pushD cb) ((Raw.valid.pushD hg).pushD hp))
    (closedAp (closedAp (closedVal r Raw.valid Raw.valid) _) _) hp)

theorem expose {t c r p} (law : Algebra.Law t c r) (hp : Closed p) :
    ap (observe r) (ap (Raw.value c) p) = out (observe r) p := by
  exact compute (result := out) law hp stepClosed fire

def precedes (C v x : D) :=
  ∃ p, Closed p ∧ sub (ap C p) x ∧ sub v (ap p first)

theorem descent {t c r x} (hr : Has 0 [] r (Rec t)) (law : Algebra.Law t c r)
    (h : Closed x) (m : pass t x) : Acc (precedes (Raw.value c)) x := by
  refine pull (F := ap (observe r)) (h := edge codes allTags) ?_ (accessible hr h m) x rfl
  rintro v y ⟨p,hp,le,hv⟩
  have u := (sub.refl (observe r)).app le
  rw [expose law hp] at u
  refine ⟨u.look _ _ _ (mark _),0,trivial,bot,cb,?_⟩
  have z : sub (field (out (observe r) p)) (field (ap (observe r) y)) := u.look 2 bot
  unfold out finish at z
  rw [project] at z
  refine sub.trans ?_ (z.seeAt _ _ _)
  rw [atBranch _ _ _ _ cb,constAt _ _ _ cb]
  exact (sub.refl _).app hv

def grow (C x : D) := ap C (diag x)
def stage (C : D) : Nat → D
  | 0 => bot
  | i+1 => grow C (stage C i)
def unionD (f : Nat → D) : D := fun a => ∃ i, f i a

theorem growthFin (C) : Tags.Fin (grow C) := finAp (constFin _) diagFin

theorem increasing (C i) : sub (stage C i) (stage C (i+1)) := by
  induction i with
  | zero => exact fun _ h => False.elim h
  | succ i ih => exact fun _ h => (growthFin C).mono ih h

theorem later (C) {i j} (h : i ≤ j) : sub (stage C i) (stage C j) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (increasing _ _)

theorem together {C us} (r : Fits (unionD (stage C)) us) : ∃ i, Fits (stage C i) us := by
  induction us with
  | nil => exact ⟨0,by simp [Fits]⟩
  | cons a us ih =>
    obtain ⟨i,s⟩ := r a List.mem_cons_self
    obtain ⟨j,k⟩ := ih (fun b h => r b (List.mem_cons_of_mem _ h))
    refine ⟨max i j,?_⟩
    intro b h
    rcases List.mem_cons.mp h with rfl|m
    · exact later _ (Nat.le_max_left i j) _ s
    · exact later _ (Nat.le_max_right i j) _ (k _ m)

theorem prefixed (C) : sub (grow C (unionD (stage C))) (unionD (stage C)) := by
  intro a h
  obtain ⟨us,g,k⟩ := growthFin C _ a h
  obtain ⟨i,w⟩ := together g
  exact ⟨i+1,k _ w⟩

theorem closedStages {C} (h : Closed C) (i) : Closed (stage C i) := by
  cases i with
  | zero => exact cb
  | succ => exact closedAp h _

theorem admitted {t c} (hc : Has 0 [] c (.arr (F t) t)) (i) :
    pass t (stage (Raw.value c) i) := by
  induction i with
  | zero => exact basic _ _ _ _
  | succ i ih =>
    have u := fundamental (z := codes) (W := allTags) (σ := initial) hc
      trivial Raw.valid Raw.valid (fun _ => ⟨0,trivial,rfl⟩) (by intro i u g; simp at g)
    exact u _ (diagClosed _) (diagPass (closedStages (closedVal c Raw.valid Raw.valid) i) ih)

theorem noBound {t c r x} (hr : Has 0 [] r (Rec t)) (law : Algebra.Law t c r)
    (h : Closed x) (m : pass t x) (u : ∀ i, sub (stage (Raw.value c) i) x) : False := by
  let C := Raw.value c
  let v := unionD (stage C)
  have cv : Closed v := by
    rintro a b e ⟨i,k⟩
    exact ⟨i,closedStages (closedVal c Raw.valid Raw.valid) i e k⟩
  have le : sub v x := by
    rintro a ⟨i,k⟩
    exact u i _ k
  have child : sub v (ap (diag v) first) := by rw [selected cv]; exact .refl _
  have a := descent hr law h m
  have b : precedes C v x := ⟨_,diagClosed v,(prefixed C).trans le,child⟩
  exact noSelf (a.inv b) ⟨_,diagClosed v,prefixed C,child⟩

-- Variance for the unary Tags interpretation, following Instances.Variance.
theorem vary {z : Codes} {W : World} {c d : Can} (sub : ∀ x, c.holds x → d.holds x)
    (t : Ty) (ρ j x) :
    (Instances.sign true j t → holds z W t (extendAt j c ρ) x → holds z W t (extendAt j d ρ) x) ∧
    (Instances.sign false j t → holds z W t (extendAt j d ρ) x → holds z W t (extendAt j c ρ) x) := by
  induction t generalizing ρ j x with
  | var i =>
    by_cases h : i = j
    · subst i
      simp only [Instances.sign,holds,extendAt,Nat.lt_irrefl,↓reduceIte]
      exact ⟨fun _ => sub _,fun s => False.elim (by have := s trivial; contradiction)⟩
    · simp [Instances.sign,holds,extendAt,h]
  | arr a b ha hb =>
    constructor
    · intro p f u g r
      exact (hb _ _ _).1 p.2 (f _ g ((ha _ _ _).2 p.1 r))
    · intro p f u g r
      exact (hb _ _ _).2 p.2 (f _ g ((ha _ _ _).1 p.1 r))
  | all b ih =>
    constructor
    · intro p f i a m
      rw [← Tags.next]
      exact (ih _ _ _).1 p (by rw [Tags.next]; exact f i a m)
    · intro p f i a m
      rw [← Tags.next]
      exact (ih _ _ _).2 p (by rw [Tags.next]; exact f i a m)

def ends (j : Nat) : Ty → Prop
  | .var i => i = j
  | .arr _ b => ends j b
  | .all b => ends (j+1) b

/-- Only the binder of the final result variable is tested. -/
def quiet : Ty → Prop
  | .var _ => False
  | .arr _ b => quiet b
  | .all b => (ends 0 b ∧ Instances.sign true 0 b) ∨ quiet b

theorem distribute (f : Nat → D) (u : D) :
    ap (unionD f) u = unionD (fun i => ap (f i) u) := by
  funext a
  apply propext
  constructor
  · rintro ⟨us,⟨i,h⟩,v⟩
    exact ⟨i,us,h,v⟩
  · rintro ⟨i,us,h,v⟩
    exact ⟨us,⟨i,h⟩,v⟩

abbrev sat := holds codes allTags

theorem withTiny {t j} (e : ends j t) (σ : Assignment) (h : σ j = tiny)
    (f : Nat → D) (u : ∀ i, sat t σ (f i)) : sat t σ (unionD f) := by
  induction t generalizing j σ f with
  | var k =>
    change k = j at e
    subst k
    have b (i) : f i = bot := by
      have m : (σ j).holds (f i) := u i
      rwa [h] at m
    change (σ j).holds _
    rw [h]
    change unionD f = bot
    funext a
    simp [unionD,b,bot]
  | arr a b _ ih =>
    intro x hx v
    rw [distribute]
    exact ih e σ h _ (fun i => u i x hx v)
  | all b ih =>
    intro k w c
    rw [distribute]
    exact ih (j := j+1) e (extendAt 0 c σ) (by simp [extendAt,h]) _ (fun i => u i k w c)

theorem unionPass {t} (e : quiet t) (σ : Assignment) (f : Nat → D)
    (u : ∀ i, sat t σ (f i)) : sat t σ (unionD f) := by
  induction t generalizing σ f with
  | var => exact False.elim e
  | arr a b _ ih =>
    intro x hx v
    rw [distribute]
    exact ih e σ _ (fun i => u i x hx v)
  | all b ih =>
    intro k w c
    rw [distribute]
    rcases e with ⟨z,s⟩ | e
    · have le : ∀ x, tiny.holds x → c.holds x := by
        intro x a
        change x = bot at a
        exact a.symm ▸ c.base
      apply (vary (z := codes) (W := allTags) le b σ 0 _).1 s
      exact withTiny z _ rfl _ (fun i => u i k w tiny)
    · exact ih e _ _ (fun i => u i k w c)

theorem noRule {t c r} (e : quiet t) (hc : Has 0 [] c (.arr (F t) t))
    (hr : Has 0 [] r (Rec t)) : ¬ Algebra.Law t c r := by
  intro law
  have h : Closed (unionD (stage (Raw.value c))) := by
    rintro a b s ⟨i,u⟩
    exact ⟨i,closedStages (closedVal c Raw.valid Raw.valid) i s u⟩
  exact noBound hr law h (unionPass e initial _ (admitted hc)) (fun i _ u => ⟨i,u⟩)

theorem noQuantified {t c r} (e : quiet t) (hc : Has 0 [] c (.arr (P t) t))
    (hr : Has 0 [] r (RType t)) : ¬ Algebra.Law t c r := by
  intro law
  have h := Height.obstruction (z := codes) (W := allTags) hc hr law
    Raw.valid Raw.valid trivial (fun _ => ⟨0,trivial,rfl⟩) initial
  exact h.2 ⟨_,limitClosed (closedVal c Raw.valid Raw.valid),
    unionPass e initial _ (fun i => (h.1 i).2.1),fun i _ k => ⟨i,k⟩⟩

-- ∀A.(∀X.(X→X)→(∀Y.Y→X)→A→X)→A. The negative X binder is unsafe.
def exampleT : Ty :=
  let x := Ty.var 0
  .all (.arr (.all (.arr (.arr x x) (.arr (.all (.arr x (.var 1))) (.arr (.var 1) x)))) x)

theorem outside : exampleT.ok 0 ∧ quiet exampleT ∧ ¬ Diagonal.check true exampleT := by
  simp [exampleT,Ty.ok,quiet,ends,Instances.sign,Diagonal.check,Diagonal.safe]


/-- Any token transformation copying one branch of pairing has this
property on equal inputs. This statement is in the tagged model. -/
def Copies (C : D) (U : Bool → Tok → Tok) :=
  ∀ b a x, Closed x → (grow C x (U b a) ↔ x a)

def route (U : Bool → Tok → Tok) (a : Tok) : List Bool → Tok
  | [] => a
  | b :: w => U b (route U a w)

theorem seed {t c r} (hr : Has 0 [] r (Rec t)) (law : Algebra.Law t c r) :
    ∃ a, ap (Raw.value c) bot a := by
  apply Classical.byContradiction
  intro h
  apply Interaction.live (f := F (.var 0)) hr law
  funext a
  exact propext ⟨fun u => False.elim (h ⟨a,u⟩), fun u => False.elim u⟩

theorem birth {C U a} (k : Closed C) (m : Copies C U) (s : ap C bot a)
    (w : List Bool) (i : Nat) : stage C i (route U a w) ↔ w.length < i := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => exact iff_of_false (fun e => e) (by simp)
    | succ i =>
      have u : sub bot (diag (stage C i)) := fun _ e => False.elim e
      exact iff_of_true ((sub.refl C).app u a s) (Nat.zero_lt_succ _)
  | cons b w ih =>
    cases i with
    | zero => exact iff_of_false (fun e => e) (by simp)
    | succ i =>
      rw [stage,route,m b _ _ (closedStages k i),ih,List.length_cons]
      exact Nat.succ_lt_succ_iff.symm


def pick (b : Bool) : D :=
  absD fun _ => absD fun x => absD fun y => if b then y else x
theorem pickClosed (b : Bool) : Closed (pick b) := by
  cases b
  · exact firstClosed
  · exact closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
      closedAbs finId fun _ h => h
theorem pickAt (b : Bool) (x : Bool → D) (h : ∀ i, Closed (x i)) :
    ap (ap (ap (pick b) bot) (x false)) (x true) = x b := by
  cases b
  · exact firstAt cb (h false) (h true)
  · simp only [pick,if_true]
    rw [eval (constFin _) cb,eval (constFin _) (h false),eval finId (h true)]

def pack (x : Bool → D) := absD fun b => ap (ap (ap b bot) (x false)) (x true)
theorem packFin (x : Bool → D) :
    Tags.Fin (fun b => ap (ap (ap b bot) (x false)) (x true)) :=
  finAp (finAp (finAp finId (constFin _)) (constFin _)) (constFin _)
theorem packClosed (x) : Closed (pack x) :=
  closedAbs (packFin x) fun _ h => closedAp (closedAp (closedAp h _) _) _

def probe (b : Bool) := absD fun _ => absD fun _ => absD fun _ =>
  absD fun p => ap p (pick b)
theorem probeClosed (b) : Closed (probe b) :=
  closedAbs (constFin _) fun _ _ => closedAbs (constFin _) fun _ _ =>
    closedAbs (constFin _) fun _ _ => closedAbs (finAp finId (constFin _))
      fun _ h => closedAp h _

theorem projectPair {t c r} (law : Algebra.Law t c r) (b) (x : Bool → D)
    (h : ∀ i, Closed (x i)) :
    ap (ap (ap (Raw.value r) bot) (probe b)) (ap (Raw.value c) (pack x)) = x b := by
  refine (compute (result := fun _ p => ap p (pick b)) law (packClosed x)
    (probeClosed b) ?_).trans ?_
  · intro u j k p hu hj hk hp
    rw [probe,eval (constFin _) hu,eval (constFin _) hj,eval (constFin _) hk,
      eval (finAp finId (constFin _)) hp]
  · rw [pack,eval (packFin _) (pickClosed _),pickAt b x h]

def Emb (C : D) (U : Bool → Tok → Tok) :=
  ∀ b a (x : Bool → D), (∀ i, Closed (x i)) → (ap C (pack x) (U b a) ↔ x b a)

theorem copies {C U} (h : Emb C U) : Copies C U :=
  fun b a x hx => h b a (fun _ => x) (fun _ => hx)

theorem up {C : D} {x y : Bool → D} (h : ∀ i, sub (x i) (y i)) :
    sub (ap C (pack x)) (ap C (pack y)) := by
  apply (sub.refl _).app
  intro a
  exact (((sub.refl (ap (hull (dom a)) bot)).app (h false)).app (h true)) (cod a)

theorem embeddings {t c r} (law : Algebra.Law t c r) : ∃ U, Emb (Raw.value c) U := by
  classical
  unfold Emb
  suffices ∀ b a, ∃ u, ∀ x : Bool → D, (∀ i, Closed (x i)) →
      (ap (Raw.value c) (pack x) u ↔ x b a) from
    ⟨fun b a => Classical.choose (this b a),fun b a => Classical.choose_spec (this b a)⟩
  intro b a
  let lo : Bool → D := fun i => if i = b then point a else bot
  let hi : Bool → D := fun i v => i = b → ¬ Ent v a
  have cl : ∀ i, Closed (lo i) := by
    intro i
    unfold lo
    split
    · exact cp _
    · exact cb
  have ch : ∀ i, Closed (hi i) := fun _ _ _ e w d z => w d (e.trans z)
  have loHit : lo b a := by simp [lo,point,Ent.refl]
  rw [← projectPair law b lo cl] at loHit
  obtain ⟨us,m,f⟩ := loHit
  have fail : ¬ Fits (ap (Raw.value c) (pack hi)) us := by
    intro k
    have z : hi b a := by rw [← projectPair law b hi ch]; exact ⟨us,m,k⟩
    exact z rfl .refl
  obtain ⟨u,d⟩ := Classical.not_forall.mp fail
  have mem : u ∈ us := Classical.byContradiction fun nm => d fun hm => False.elim (nm hm)
  refine ⟨u,fun x hx => ⟨fun p => ?_,fun v => ?_⟩⟩
  · apply Classical.byContradiction
    intro ne
    apply d
    intro _
    refine up (x := x) ?_ u p
    intro i v w eq e
    subst i
    exact ne (hx b e w)
  · refine up (x := lo) ?_ u (f u mem)
    intro i v' w
    by_cases e : i = b
    · subst i
      simp only [lo,if_true,point] at w
      exact hx b w v
    · simp [lo,e,bot] at w

end F17.Paths.Descent
