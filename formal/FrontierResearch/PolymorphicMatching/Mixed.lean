import FrontierResearch.PolymorphicMatching.Descent

namespace F17.Paths.Mixed
open Pure.Model Tags Height F17.Stream Descent
open Tags.Boundary (finId)

def top : D := fun _ => True
theorem ct : Closed top := fun _ _ _ _ => trivial
def rich : Codes where
  get i := if i = 0 then bot else top
  valid i := by split; exact cb; exact ct
  zero := rfl
abbrev test := holds rich allTags

theorem detect {x : D} (cx : Closed x) (h : ap x top = bot) : x = bot := by
  funext a
  apply propext
  refine ⟨fun u => ?_,fun v => False.elim v⟩
  have k : ap x top (cod a) := by
    -- Use closedness to view a token as an arrow.
    exact ⟨dom a,cx (Ent.arrow (a := a) (b := .arr (dom a) (cod a))
      (fun v m => ⟨v,m,.refl⟩) .refl) u,fun _ _ => trivial⟩
  rw [h] at k
  exact False.elim k

def Only (s : Ty) := ∀ σ x, Closed x → test s σ x → x = bot

/-- At the result binder choose bottom alone. At the next binder
choose all values, so any argument ending in that variable accepts top. -/
def total : Can := ⟨fun _ => True,trivial⟩

theorem anyAp (x) : ap top x = top := by
  funext a
  exact propext ⟨fun _ => trivial,fun _ => ⟨[],trivial,by simp [Fits]⟩⟩

theorem acceptsTop {s j} (e : ends j s) (σ : Assignment) (h : σ j = total) :
    test s σ top := by
  induction s generalizing σ j with
  | var i =>
    change i = j at e
    subst i
    change (σ j).holds top
    rw [h]
    trivial
  | arr a b _ ih =>
    intro x _ _
    rw [anyAp]
    exact ih e σ h
  | all b ih =>
    intro i _ d
    rw [anyAp]
    exact ih (j := j+1) e _ (by simp [extendAt,h])

def zeroLike (s : Ty) := Ty.all (.all (.arr s (.var 1)))
theorem collapse {s} (e : ends 0 s) : Only (zeroLike s) := by
  intro σ x hx h
  have a := h 1 trivial tiny 1 trivial total top ct (acceptsTop e _ rfl)
  change ap (ap (ap x top) top) top = bot at a
  exact detect hx (detect (closedAp hx _) (detect (closedAp (closedAp hx _) _) a))

/-- An argument that remains admissible after retaining finitely
many of the current candidate's values. -/
def Keeps (a : Ty) := ∀ (σ : Assignment) (c : Can) (x : D), Closed x →
  test a (extendAt 0 c σ) x →
  ∃ l : List D, (∀ y ∈ l, c.holds y) ∧ ∀ d : Can,
    (∀ y, d.holds y → c.holds y) → (∀ y ∈ l, d.holds y) → test a (extendAt 0 d σ) x

theorem negative {a} (s : Instances.sign false 0 a) : Keeps a := by
  intro σ c x _ h
  exact ⟨[],by simp,fun _ le _ => (vary le a σ 0 x).2 s h⟩

theorem slot {s} (e : Only s) : Keeps (.arr s (.var 0)) := by
  intro σ c x _ h
  refine ⟨[ap x bot],?_,?_⟩
  · intro y u
    obtain rfl := List.mem_singleton.mp u
    exact h bot cb (basic _ _ _ _)
  · intro d _ keep v hv p
    rw [e _ _ hv p]
    exact keep _ List.mem_cons_self

inductive Line : Ty → Prop
  | last : Line (.var 0)
  | arg {a b} : Keeps a → Line b → Line (.arr a b)

def rises (f : Nat → D) := ∀ i j, i ≤ j → sub (f i) (f j)

theorem finiteRange (l : List D) (f : Nat → D) :
    ∃ k, ∀ x ∈ l, (∃ i, f i = x) → ∃ i, i ≤ k ∧ f i = x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨k,h⟩ := ih
    by_cases e : ∃ i, f i = x
    · obtain ⟨i,rfl⟩ := e
      refine ⟨max k i,?_⟩
      intro y u p
      rcases List.mem_cons.mp u with rfl|m
      · exact ⟨i,Nat.le_max_right _ _,rfl⟩
      obtain ⟨j,w,v⟩ := h y m p
      exact ⟨j,Nat.le_trans w (Nat.le_max_left _ _),v⟩
    · refine ⟨k,?_⟩
      intro y u p
      rcases List.mem_cons.mp u with rfl|m
      · exact False.elim (e p)
      exact h y m p

def small (l : List D) : Can := ⟨fun x => x = bot ∨ x ∈ l, Or.inl rfl⟩

theorem closeLine {b} (line : Line b) (σ : Assignment) (c : Can)
    (f : Nat → D) (inc : rises f) (l : List D) (ok : ∀ y ∈ l, c.holds y)
    (h : ∀ d : Can, (∀ y, d.holds y → c.holds y) → (∀ y ∈ l, d.holds y) →
      ∀ i, test b (extendAt 0 d σ) (f i)) :
    test b (extendAt 0 c σ) (unionD f) := by
  induction line generalizing f l with
  | last =>
    have le : ∀ y, (small l).holds y → c.holds y := by
      intro y p
      rcases p with rfl|m
      · exact c.base
      exact ok _ m
    have mem (i) : (small l).holds (f i) := h _ le (fun _ m => Or.inr m) i
    obtain ⟨k,w⟩ := finiteRange (bot :: l) f
    have eq : unionD f = f k := by
      funext a
      apply propext
      refine ⟨?_,fun p => ⟨k,p⟩⟩
      rintro ⟨i,p⟩
      obtain ⟨j,u,v⟩ := w (f i) (List.mem_cons.mpr (mem i)) ⟨i,rfl⟩
      exact inc j k u a (v.symm ▸ p)
    rw [eq]
    exact le _ (mem k)
  | @arg a b support _ ih =>
    intro x hx m
    obtain ⟨ys,z,r⟩ := support σ c x hx m
    rw [distribute]
    refine ih _ (fun i j u => (inc i j u).app (.refl x)) (l ++ ys) ?_ ?_
    · intro y e
      exact (List.mem_append.mp e).elim (ok y) (z y)
    · intro d le keep i
      exact h d le (fun y e => keep y (List.mem_append.mpr (.inl e))) i x hx
        (r d le (fun y e => keep y (List.mem_append.mpr (.inr e))))

theorem close {b} (line : Line b) (f : Nat → D) (inc : rises f)
    (h : ∀ i, test (.all b) initial (f i)) : test (.all b) initial (unionD f) := by
  intro j w c
  rw [distribute]
  exact closeLine line initial c _ (fun i k e => (inc i k e).app (.refl _))
    [] (by simp) (fun d _ _ i => h i j w d)

theorem quantified {b c r} (line : Line b)
    (hc : Has 0 [] c (.arr (P (.all b)) (.all b)))
    (hr : Has 0 [] r (RType (.all b))) : ¬ Algebra.Law (.all b) c r := by
  intro law
  have h := Height.obstruction (z := rich) (W := allTags) hc hr law
    Raw.valid Raw.valid trivial (fun _ => ⟨0,trivial,rfl⟩) initial
  exact h.2 ⟨_,limitClosed (closedVal c Raw.valid Raw.valid),
    close line _ (fun _ _ e => Height.grow e _) (fun i => (h.1 i).2.1),fun i _ k => ⟨i,k⟩⟩

theorem boolStages {t c} (hc : Has 0 [] c (.arr (F t) t)) (i) :
    test t initial (stage (Raw.value c) i) := by
  induction i with
  | zero => exact basic _ _ _ _
  | succ i ih =>
    have u := fundamental (z := rich) (W := allTags) (σ := initial) hc
      trivial Raw.valid Raw.valid (fun _ => ⟨0,trivial,rfl⟩) (by intro i v g; simp at g)
    apply u _ (diagClosed _)
    intro b k a
    rw [diag,eval (inside _) k]
    have h := closedStages (closedVal c Raw.valid Raw.valid) i
    exact a 0 trivial (interp rich allTags t initial) _ h ih _ h ih

theorem boolean {b c r} (line : Line b)
    (hc : Has 0 [] c (.arr (F (.all b)) (.all b)))
    (hr : Has 0 [] r (Rec (.all b))) : ¬ Algebra.Law (.all b) c r := by
  intro law
  let C := Raw.value c
  let x := unionD (stage C)
  have cx : Closed x := by
    rintro a v e ⟨i,p⟩
    exact ⟨i,closedStages (closedVal c Raw.valid Raw.valid) i e p⟩
  have tx := close line _ (fun _ _ le => later _ le) (boolStages hc)
  have typing := fundamental (z := rich) (W := allTags) (σ := initial) hr
    trivial Raw.valid Raw.valid (fun _ => ⟨0,trivial,rfl⟩) (by intro i u g; simp at g)
  have acc : Acc (edge rich allTags) (ap (observe r) x) := by
    apply typing 0 trivial (trees rich allTags) step stepClosed _ x cx
    · rw [weaken]; exact tx
    intro i _ s j cj _ u cu hu p hp a
    rw [fire (rich.valid i) cj cu hp]
    apply build
    intro k _ d hd
    rw [atBranch _ _ _ _ hd,constAt _ _ _ hd]
    apply hu _ (closedAp hp _)
    apply a first firstClosed
    intro m _ q v cv hv w cw _
    rwa [firstAt (rich.valid m) cv cw]
  have u := (sub.refl (observe r)).app (prefixed C)
  change sub (ap (observe r) (ap (Raw.value c) (diag x))) (ap (observe r) x) at u
  rw [expose law (diagClosed x)] at u
  apply noSelf acc
  refine ⟨u.look _ _ _ (mark _),0,trivial,bot,cb,?_⟩
  have z := u.look 2 bot
  change sub (field (out (observe r) (diag x))) (field (ap (observe r) x)) at z
  unfold out finish at z
  rw [project] at z
  refine sub.trans ?_ (z.seeAt _ _ _)
  rw [atBranch _ _ _ _ cb,constAt _ _ _ cb,selected cx]
  exact .refl _

-- S = ∀Z.∀X.(∀Y.(Y→Y)→X)→Z
def S := zeroLike (.all (.arr (.arr (.var 0) (.var 0)) (.var 1)))
def body := Ty.arr (.arr S (.var 0)) (.arr (.arr S (.var 0)) (.var 0))
def T := Ty.all body

theorem line : Line body :=
  .arg (slot (collapse rfl)) (.arg (slot (collapse rfl)) .last)

theorem outside : T.ok 0 ∧ ¬ quiet T ∧ ¬ Diagonal.check true T ∧
    ¬ Instances.sign true 0 body ∧ ¬ Instances.sign false 0 body := by
  simp [T,body,S,zeroLike,Ty.ok,quiet,ends,Instances.sign,Diagonal.check,Diagonal.safe]

def const (x : D) := absD fun _ => x
theorem constOk {x} (h : Closed x) : Closed (const x) :=
  closedAbs (constFin _) (fun _ _ => h)
theorem constAt {x y} (h : Closed y) : ap (const x) y = x := eval (constFin _) h

def choose (i : Bool) := const (absD fun x => absD fun y => ap (if i then y else x) bot)

theorem chooseAt (i : Bool) {z x y} (hz : Closed z) (hx : Closed x) (hy : Closed y) :
    ap (ap (ap (choose i) z) x) y = ap (if i then y else x) bot := by
  unfold choose
  rw [constAt hz]
  cases i
  · simp only [Bool.false_eq_true,↓reduceIte]
    have v : Tags.Fin (fun x => absD fun _ => ap x bot) :=
      fun x a => finAp finId (constFin bot) x (cod a)
    rw [eval v hx,eval (constFin _) hy]
  · simp only [if_true]
    rw [eval (constFin _) hx,eval (finAp finId (constFin _)) hy]

theorem chooseClosed (i) : Closed (choose i) := by
  apply constOk
  cases i
  · simp only [Bool.false_eq_true,↓reduceIte]
    have v : Tags.Fin (fun x => absD fun _ => ap x bot) :=
      fun x a => finAp finId (constFin bot) x (cod a)
    exact closedAbs v fun _ h => constOk (closedAp h _)
  · simp only [if_true]
    exact closedAbs (constFin _) fun _ _ => closedAbs (finAp finId (constFin _))
      fun _ h => closedAp h _

theorem choosePass (i) : test T initial (choose i) := by
  intro j _ c x hx p y hy q
  rw [chooseAt i (rich.valid j) hx hy]
  cases i
  · exact p bot cb (basic _ _ _ _)
  · exact q bot cb (basic _ _ _ _)

def samples (n : Nat) := choose (decide (n ≠ 0))

theorem fails : ¬ test T initial (unionD samples) := by
  let x := point (token 0)
  let y := point (token 1)
  let c := small [x,y]
  have hx : Closed (const x) := constOk (cp _)
  have hy : Closed (const y) := constOk (cp _)
  intro h
  have m := h 0 trivial c _ hx (by
    intro u hu _
    rw [constAt hu]
    exact Or.inr List.mem_cons_self) _ hy (by
    intro u hu _
    rw [constAt hu]
    exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [distribute,distribute,distribute] at m
  let v := unionD fun i => ap (ap (ap (samples i) bot) (const x)) (const y)
  have a : v (token 0) := by
    refine ⟨0,?_⟩
    change ap (ap (ap (choose false) bot) (const x)) (const y) (token 0)
    rw [chooseAt false cb hx hy,if_neg (by decide),constAt cb]
    exact Ent.refl
  have b : v (token 1) := by
    refine ⟨1,?_⟩
    change ap (ap (ap (choose true) bot) (const x)) (const y) (token 1)
    rw [chooseAt true cb hx hy,if_pos rfl,constAt cb]
    exact Ent.refl
  change v = bot ∨ v ∈ [x,y] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with e|e|e
  · rw [e] at a
    exact a
  · rw [e] at b
    exact Nat.zero_ne_one (Tags.unique b)
  · rw [e] at a
    exact Nat.one_ne_zero (Tags.unique a)

end F17.Paths.Mixed
