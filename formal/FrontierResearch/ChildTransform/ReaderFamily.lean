import FrontierResearch.ChildTransform.Head

/-! A finite observation argument for the reader itself. The sign check
    permits nested private quantifiers on either side of an arrow and
    arbitrary input types with the appropriate private result name.
    The separate extraction from N(Q) to Q uses open normal forms on paper. -/
namespace F17.ChildTransform.ReaderFamily
open Pure.Model F17.Stream Tm Positions
open Tags (bot ap cb apBot closedAp closedVal)
open Fibre (Few Rel Pred arrow)
open Returning (endsAt)

/-- d is the de Bruijn index of the answer. p j is true precisely for a
    private binder j at the same sign as the current node. -/
inductive Shape : Nat → (Nat → Bool) → Ty → Prop where
  | ans {d p} : Shape d p (.var d)
  | arr {d p a b} : Shape d (fun i => !p i) a → Shape d p b → Shape d p (.arr a b)
  | opaqueArg {d p j a b} : j < d → p j = true → endsAt j a = true →
      Shape d p b → Shape d p (.arr a b)
  | quant {d p b} : Shape (d+1) (fun | 0 => true | i+1 => p i) b → Shape d p (.all b)

def Reader := Shape 0 (fun _ => false)

theorem Shape.ends {d p t} (h : Shape d p t) : endsAt d t = true := by
  induction h with
  | ans => simp [endsAt]
  | arr _ _ _ ih | opaqueArg _ _ _ _ ih | quant _ ih => exact ih

/-- This auxiliary test can use only the total relation at each tag.
    We use typing only for the original policies of Positions. -/
abbrev Rule := Bool → Can → Prop
def onlyTotal : Rule := fun _ c => c = total

def test (u : Rule) : Ty → Assignment → Rel
  | .var i, ρ => (ρ i).rel
  | .arr a b, ρ => arrow (test u a ρ) (test u b ρ)
  | .all b, ρ => fun x y => ∀ i c, u i c →
      test u b (insertAt 0 c ρ) (ap x (codeAt i)) (ap y (codeAt i))

theorem ordinary (e t ρ) : holds e t ρ = test (admit e) t ρ := by
  induction t generalizing ρ with
  | var => rfl
  | arr a b ha hb => simp only [holds,check,test] at ha hb ⊢; rw [ha,hb]
  | all b ih =>
    simp only [holds,two] at ih
    simp only [holds,two,check,test,ih]

theorem terminal {j t ρ} (a : endsAt j t = true) (h : ρ j = total) (u x y) :
    test u t ρ x y := by
  induction t generalizing j ρ x y with
  | var i =>
    simp [endsAt] at a
    subst i
    change (ρ j).rel x y
    rw [h]
    trivial
  | arr _ _ _ ih => intro x y _ _ _; exact ih a h _ _
  | all _ ih => intro i c _; exact ih (j := j+1) (ρ := insertAt 0 c ρ) a h _ _

/-- The assignment that must be total changes sides in an arrow domain.
    At a binder, choose total on the left for any test on the right. -/
theorem compare {d p t} (a : Shape d p t) {u v : Rule}
    (hu : ∀ i, u i total) (hv : ∀ i, v i total)
    {ρ τ : Assignment} (atD : ρ d = τ d)
    (priv : ∀ j, j < d → (if p j then ρ j else τ j) = total)
    {x y} (h : test u t ρ x y) : test v t τ x y := by
  induction a generalizing ρ τ u v x y with
  | ans => simp only [test,atD] at h ⊢; exact h
  | @arr d p a b _ _ ha hb =>
    intro l r cl cr arg
    apply hb hu hv atD priv
    apply h l r cl cr
    apply ha hv hu atD.symm _ arg
    intro j lt
    specialize priv j lt
    cases e : p j <;> simpa [e] using priv
  | opaqueArg lt pos ends _ ih =>
    intro l r cl cr _
    apply ih hu hv atD priv
    apply h l r cl cr
    exact terminal ends (by simpa only [pos,ite_true] using priv _ lt) _ _ _
  | @quant d p b _ ih =>
    intro i c _
    refine ih hu hv (ρ := insertAt 0 total ρ) (τ := insertAt 0 c τ)
      atD ?_ (h i total (hu i))
    intro j lt
    cases j with
    | zero => rfl
    | succ j => exact priv j (Nat.lt_of_succ_lt_succ lt)

abbrev flat := test onlyTotal

theorem collapse {t} (a : Reader t) (e ρ) : holds e t ρ = flat t ρ := by
  rw [ordinary]
  funext x y
  have ha : ∀ i, admit e i total := fun _ => Or.inr (Or.inl rfl)
  have ht : ∀ i, onlyTotal i total := fun _ => rfl
  exact propext ⟨compare a ha ht rfl (fun _ h => False.elim (Nat.not_lt_zero _ h)),
    compare a ht ha rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))⟩

theorem flatAll (t ρ x y) : flat (.all t) ρ x y ↔
    ∀ i, flat t (insertAt 0 total ρ) (ap x (codeAt i)) (ap y (codeAt i)) :=
  ⟨fun h i => h i total rfl, fun h i c hc => by
    change c = total at hc
    subst c
    exact h i⟩

def Small (ρ : Assignment) := ∀ j, ρ j = bit ∨ ρ j = total

theorem extend {ρ} (h : Small ρ) : Small (insertAt 0 total ρ) := by
  intro i
  cases i with
  | zero => exact .inr rfl
  | succ i => exact h i

theorem flatFew (t) {ρ} (h : Small ρ) : Few (flat t ρ) := by
  induction t generalizing ρ with
  | var i =>
    change Few (ρ i).rel
    rcases h i with e|e <;> rw [e]
    · exact few (.var 0)
    · exact ⟨[fun _ => True],fun _ => List.mem_singleton.mpr rfl⟩
  | arr _ _ ha hb => exact Fibre.fewArrow (ha h) (hb h)
  | all b ih =>
    obtain ⟨rs,f⟩ := ih (extend h)
    let query (i : Bool) (p : Pred) : Pred := fun g => p (ap g (codeAt i))
    let ls := [false,true].flatMap (fun i => rs.map (query i))
    refine ⟨Fibre.meets ls, fun x => ?_⟩
    let askAt (i : Bool) := query i (flat b (insertAt 0 total ρ) (ap x (codeAt i)))
    rw [show flat (.all b) ρ x = (fun y => ∀ i, askAt i y) from
      funext fun y => propext (flatAll _ _ _ _)]
    exact Fibre.inter askAt (fun i => List.mem_flatMap.mpr
      ⟨i,by cases i <;> simp,List.mem_map.mpr ⟨_,f _,rfl⟩⟩)

theorem flatHigh (t) {ρ} (h : Small ρ) : flat t ρ big big := by
  induction t generalizing ρ with
  | var i =>
    change (ρ i).rel big big
    rcases h i with e|e <;> rw [e]
    · exact Iff.rfl
    · trivial
  | arr _ _ _ ih =>
    intro x y _ _ _
    rw [bigAp,bigAp]
    exact ih h
  | all _ ih =>
    rw [flatAll]
    intro i
    rw [bigAp]
    exact ih (extend h)

theorem flatEmpty {t j ρ x} (a : endsAt j t = true) (h : Small ρ) (r : ρ j = bit)
    (cx : Closed x) (p : flat t ρ bot x) : x = bot := by
  induction t generalizing j ρ x with
  | var i =>
    simp [endsAt] at a
    subst i
    change (ρ j).rel bot x at p
    rw [r] at p
    exact Iff.mp p rfl
  | arr u _ _ ih =>
    have q := p big big bigClosed bigClosed (flatHigh u h)
    rw [apBot] at q
    exact detect cx (ih a h r (closedAp cx _) q)
  | all _ ih =>
    have q := (flatAll _ _ _ _).mp p true
    rw [apBot] at q
    exact detect cx (ih (j := j+1) a (extend h) r (closedAp cx _) q)

theorem joinTests {t x y} (p : Reader t) (a : holds False (.all t) σ x y)
    (r : R t (read x) (read y)) : R (.all t) x y := by
  intro i c e
  by_cases b : i = false ∨ c = total
  · change holds True t (insertAt 0 c σ) _ _
    rw [collapse p, ← collapse p False]
    exact a i c (b.imp_right Or.inl)
  · rcases e with h|h|⟨_,rfl⟩
    · exact False.elim (b (Or.inl h))
    · exact False.elim (b (Or.inr h))
    · have : i = true := by cases i <;> simp_all
      subst i
      rw [show insertAt 0 bit σ = σ by funext i; cases i <;> rfl]
      exact r

theorem smallBits : Small σ := fun _ => Or.inl rfl

theorem rows {t} (p : Reader t) : Few (R t) := by
  rw [R,collapse p]
  exact flatFew _ smallBits

theorem separates {t x} (p : Reader t) (c : Closed x) (r : R t bot x) : x = bot := by
  rw [R,collapse p] at r
  exact flatEmpty (Shape.ends p) smallBits rfl c r

/-- The orbit from Point, now using finite rows at the larger grammar.
    Reflection follows from the two self-case equations via casesReflect. -/
theorem strict {Γ t s} (p : Reader t) (hs : Has 0 Γ s (.arr (.all t) (.all t)))
    (rev : Reflects (.all t) s) : ap (Raw.value s) bot = bot := by
  have a := Shape.ends p
  have self (k) : R t (orbit s k) (orbit s k) := by
    induction k with
    | zero => exact basic _ _ _
    | succ k ih =>
      apply readPair
      apply atBottom hs True _ _ (closedMask (good s k)) (closedMask (good s k))
      exact joinTests p (safe a _ _) (by rw [back]; exact ih)
  have down {i j} (r : R t (orbit s (i+1)) (orbit s (j+1))) :
      R t (orbit s i) (orbit s j) := by
    have h := rev _ _ (closedMask (good s i)) (closedMask (good s j))
      (joinTests p (atBottom hs False _ _ (closedMask (good s i)) (closedMask (good s j))
        (safe a _ _)) r)
    have e := readPair h
    rwa [back,back] at e
  have descend (i j) (lt : i < j) (r : R t (orbit s i) (orbit s j)) :
      ap (Raw.value s) bot = bot := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl _ lt)
      | succ j =>
        have z : ap (Raw.value s) (mask (orbit s j)) = bot :=
          detect (closedAp (closedVal _ Raw.valid Raw.valid) _) (separates p (good s (j+1)) r)
        have h := mono (show Square.subsetD bot (mask (orbit s j)) from
          fun _ v => False.elim v) (Raw.value s)
        rw [z] at h
        exact funext fun _ => propext ⟨h _,False.elim⟩
    | succ i ih =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ lt)
      | succ j => exact ih j (Nat.lt_of_succ_lt_succ lt) (down r)
  obtain ⟨i,j,lt,e⟩ := Fibre.repeatRow (rows p) (orbit s)
  exact descend i j lt (by rw [e]; exact self j)

/-- No two self-case equations, including with the free variable p:P(O). -/
theorem noReaderCases {Γ t z s h} (p : Reader t) :
    ¬ Cases Γ (.all t) z s h := by
  intro q
  have eq := strict p q.step (casesReflect q)
  have sub := mono (show Square.subsetD (ap (Raw.value s) bot) (Raw.value z) from by
    rw [eq]; exact fun _ e => False.elim e) (ap (ap (Raw.value h) bot) big)
  rw [higher q cb bigClosed cb,lower q cb bigClosed,bigAp] at sub
  exact sub .ground trivial

/-- An opaque domain containing its own quantifier, ending at C. -/
def nested := Ty.all (.arr (.all (.arr (.arr (.var 0) (.var 2)) (.var 1)))
                          (.arr (.var 1) (.var 1)))

theorem nestedReader : Reader nested :=
  .quant (.opaqueArg (j := 0) (Nat.zero_lt_succ _) rfl rfl (.arr .ans .ans))

/-- A private C under two more arrow domains, even in a negative binder.
    Section 3 gives the further argument needed at the outer carrier. -/
def deep := Ty.arr (.all (.arr (.arr (.arr (.var 0) (.var 1)) (.var 1)) (.var 1))) (.var 0)

theorem deepReader : Reader deep :=
  .arr (.quant (.arr (.arr (.opaqueArg (j := 0) (Nat.zero_lt_succ _) rfl rfl .ans) .ans)
    .ans)) .ans

theorem deepCases {z s h} : ¬ Cases [P O] (.all deep) z s h :=
  noReaderCases deepReader

theorem nestedBeyondP : ¬ Fibre.Body nested := by
  intro h
  unfold nested at h
  cases h

/-- ∀D.∀C.(C→D)→C→D has both signs of the private terminal. -/
def mixed := Ty.all (.arr (.arr (.var 0) (.var 1)) (.arr (.var 0) (.var 1)))

theorem mixedRejected : ¬ Reader mixed := by
  intro h
  cases h with
  | quant inner =>
    cases inner with
    | opaqueArg lt _ last _ =>
      simp [endsAt] at last
      omega
    | arr a _ =>
      cases a with
      | arr arg _ => cases arg
      | opaqueArg _ sign last _ =>
        simp [endsAt] at last
        subst_vars
        contradiction

/-- A private name C appears inside the input ending at B of a
    different binder. The finite rows use no condition on its variance. -/
def crossBody :=
  let branch := Ty.arr (.arr (.var 0) (.var 1)) (.var 1)
  let opaqueTy := Ty.arr (.arr (.var 1) (.var 0)) (.var 0)
  let extra := Ty.all (.arr opaqueTy (.var 2))
  Ty.arr (.all (.arr branch (.arr extra (.var 1)))) (.arr (.var 0) (.var 0))

theorem crossReader : Reader crossBody :=
  .arr (.quant (.arr (.arr (.opaqueArg (j := 0) (by decide) rfl rfl .ans) .ans)
    (.arr (.quant (.opaqueArg (j := 0) (by decide) rfl rfl .ans)) .ans)))
    (.arr .ans .ans)

theorem crossCases {Γ z s h} : ¬ Cases Γ (.all crossBody) z s h :=
  noReaderCases crossReader

/-- The two right types in the stop transfer need not coincide.
    I compares V with its specialization W. The constant reader instead
    takes an arbitrary N. This statement concerns relations on inputs. -/
theorem stopSlice {V W N Q Q' : Type}
    (I : V → W → Prop) (J : Q → Q' → Prop)
    (inert : V → Prop) (cover : ∀ x, inert x → ∀ w, I x w)
    {y : V} {w : W} (related : I y w)
    (d : V → Q) (d' : W → Q') (typed : ∀ x z, I x z → J (d x) (d' z)) :
    ∃ K : V → N → Prop, (∀ x, inert x → ∀ r, K x r) ∧ (∀ r, K y r) ∧
      (∀ x r, K x r → J (d x) ((fun _ : N => d' w) r)) ∧
      ((∀ x z, I x z) → ∀ x r, K x r) :=
  ⟨fun x _ => I x w, fun x h _ => cover x h w, fun _ => related,
    fun x _ h => typed x w h, fun all x _ => all x w⟩

/-- With Q closed, these are the actual types K(A) and N(Q) of the question. -/
def carrier (q : Ty) :=
  Ty.all (.arr (.var 0) (.arr (PositiveEncoding.channel q) (.var 0)))

theorem carrierOK {q : Ty} (hq : q.ok 0) : (carrier q).ok 0 := by
  have : q.ok 2 := larger (larger hq)
  simp [carrier,PositiveEncoding.channel,Ty.ok,this]

theorem bodyValue {s n} (hs : Has 0 [] s (.arr n n)) (x t b l) :
    Tags.val (body s) (push t Raw.empty) (push l (push b (push x Raw.empty))) =
    ap (ap (ap (ap (Raw.value s) x) t) b) l := by
  simp only [body,Tags.val,PositiveEncoding.readClosedTerm hs,Raw.ignore hs]
  rfl

/-- The child head is impossible with both laws, for arbitrary Q. -/
theorem child {q s h z m} (cases : Case (carrier q) (carrier q) z s h) (p : ChildHead m) :
    ¬ Conv (body s) m := by
  intro e
  have v := Tags.sound e (Raw.valid.pushD bigClosed)
    (((Raw.valid.pushD cb).pushD bigClosed).pushD bigClosed)
  rw [bodyValue cases.step,p.empty] at v
  have c : Closed (ap (Raw.value s) bot) := closedAp (closedVal _ Raw.valid Raw.valid) _
  exact Raw.live cases (detect c (detect (closedAp c _) (detect (closedAp (closedAp c _) _) v)))

/-- The base head fails the open successor equation alone. -/
theorem base {q s h} (hs : Has 0 [] s (.arr (carrier q) (carrier q)))
    (hh : Has 0 [] h (selector (carrier q) (carrier q)))
    (law : Conv (app (app (app h (var 0)) (var 2)) (app s (var 1))) (app (var 2) (var 1))) :
    ¬ Conv (body s) (var 1) := by
  intro e
  have ev {x} (cx : Closed x) {t b l} (ct : Closed t) (cb₁ : Closed b) (cl : Closed l) :
      ap (ap (ap (ap (Raw.value s) x) t) b) l = b := by
    have p := Tags.sound e (Raw.valid.pushD ct) (((Raw.valid.pushD cx).pushD cb₁).pushD cl)
    rwa [bodyValue hs] at p
  have cs : Closed (Raw.value s) := closedVal _ Raw.valid Raw.valid
  have same : ap (Raw.value s) bot = ap (Raw.value s) big := by
    apply PositiveEncoding.Signal.sameValue (closedAp cs _) (closedAp cs _)
    intro t ct
    apply PositiveEncoding.Signal.sameValue (closedAp (closedAp cs _) _) (closedAp (closedAp cs _) _)
    intro b cb₁
    apply PositiveEncoding.Signal.sameValue (closedAp (closedAp (closedAp cs _) _) _)
      (closedAp (closedAp (closedAp cs _) _) _)
    intro l cl
    rw [ev cb ct cb₁ cl,ev bigClosed ct cb₁ cl]
  have next {x} (cx : Closed x) :
      ap (ap (ap (Raw.value h) bot) Continuation.ident) (ap (Raw.value s) x) = x := by
    have v := Tags.sound law Raw.valid
      (((Raw.valid.pushD Continuation.identClosed).pushD cx).pushD cb)
    simp only [Tags.val,Raw.ignore hh,Raw.ignore hs] at v
    exact v.trans (Continuation.identAp cx)
  have v := next cb
  rw [same,next bigClosed] at v
  exact show bot .ground from v ▸ (show big .ground from trivial)

end F17.ChildTransform.ReaderFamily
