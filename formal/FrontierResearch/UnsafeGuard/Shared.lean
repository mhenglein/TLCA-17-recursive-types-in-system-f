/- Transfer for (∀Y.Y→(Y→B)→B)→B. All semantic values are closed.
A map of positions acts on both the argument and the function. -/
namespace F17.UnsafeGuard.Shared

abbrev I := Bool × Bool
abbrev Vec (D : Type) := I → D
abbrev Test (D : Type) := Vec D → Prop
abbrev Policy (T D : Type) := T → Test D → Prop
abbrev Link := I → I → Prop

def full : Link := fun _ _ => True
def link (c : I → Bool) : Link := fun i j => c i = c j
def axis (c : I → Bool) := c = Prod.fst ∨ c = Prod.snd

variable {T D : Type}

def diag (x : D) : Vec D := fun _ => x
def pull (m : I → I) (u : Vec D) : Vec D := fun k => u (m k)
def image (m : I → I) (q : Test D) : Test D :=
  fun v => ∃ u, q u ∧ pull m u = v

def option (C : D → Prop) (e : Link) : Test D :=
  fun x => (∀ i, C (x i)) ∧ ∀ i j, e i j → x i = x j

/-- The new test includes the moved direct argument and stays inside
the image of the old test. This also transports the function input. -/
def fits (w : Test D → Prop) (q : Test D) (u : Vec D) (m : I → I) :=
  ∃ r, w r ∧ r (pull m u) ∧ ∀ z, r z → image m q z

def covers (W V : Policy T D) :=
  ∀ t q, W t q → ∀ u, q u → ∃ r, V t r ∧ r u ∧ ∀ z, r z → q z

def moves (W V : Policy T D) :=
  ∀ t q, W t q → ∀ u, q u → ∀ i j : I, i ≠ j → ∀ x y : I,
    ∃ m, m i = x ∧ m j = y ∧ fits (V t) q u m

variable (ap : D → D → D) (code : T → D)

def act (f x : Vec D) : Vec D := fun i => ap (f i) (x i)
def arr (q b : Test D) : Test D := fun f => ∀ u, q u → b (act ap f u)
def run (d : Vec D) (t : T) (u h : Vec D) :=
  act ap (act ap (act ap d (diag (code t))) u) h
def family (W : Policy T D) (b : Test D) : Test D :=
  fun d => ∀ t q, W t q → ∀ u, q u → ∀ h, arr ap q b h → b (run ap code d t u h)
def input (W : Policy T D) (b : Test D) := arr ap (family ap code W b) b

variable {W V : Policy T D}

theorem sameBase (p : covers W V) (b : Test D) {f : Vec D}
    (ok : input ap code W b f) : input ap code V b f := by
  intro d hd
  apply ok
  intro t q w u z h hh
  obtain ⟨r,v,m,k⟩ := p t q w u z
  exact hd t r v u m h (fun x a => hh x (k x a))

theorem complete (p : moves W V) {C : D → Prop} {e : Link} {d : Vec D}
    (ok : family ap code V (option C e) d)
    {i j} (ne : i ≠ j) (edge : e i j) :
    ∃ v, family ap code W (option C full) v ∧ v i = d i ∧ v j = d j := by
  let s := fun k => if k = i then i else j
  refine ⟨pull s d,?_,by simp [pull,s],by simp [pull,s,Ne.symm ne]⟩
  intro t q w u z h good
  let r := fun l k => ap (ap (ap (d l) (code t)) (u k)) (h k)
  have both (x y : I) : C (r i x) ∧ C (r j y) ∧ r i x = r j y := by
    obtain ⟨m,a,b,v,l,n,k⟩ := p t q w u z i j ne x y
    have mh : arr ap v (option C e) (pull m h) := by
      intro arg hv
      obtain ⟨g,hg,rfl⟩ := k arg hv
      have t0 := good g hg
      exact ⟨fun l => t0.1 (m l),fun l l' _ => t0.2 (m l) (m l') trivial⟩
    have out := ok t v l _ n _ mh
    simpa only [run,act,diag,pull,a,b,r] using
      And.intro (out.1 i) (And.intro (out.1 j) (out.2 i j edge))
  have common (k : I) : r (s k) k = r j j := by
    dsimp [s]
    split
    · exact (both k j).2.2
    · exact (both i k).2.2.symm.trans (both i j).2.2
  have val (k : I) : C (r (s k) k) := by
    rw [common]
    exact (both i j).2.1
  exact ⟨val,fun k l _ => (common k).trans (common l).symm⟩

theorem missingBase (p : moves W V) {C : D → Prop}
    {e : Link} (partner : ∀ i, ∃ j, i ≠ j ∧ e i j) {f : Vec D}
    (ok : input ap code W (option C full) f) :
    input ap code V (option C e) f := by
  intro d good
  constructor
  · intro i
    obtain ⟨j,ne,edge⟩ := partner i
    obtain ⟨v,h,a,_⟩ := complete ap code p good ne edge
    simpa only [act,a] using (ok v h).1 i
  · intro i j edge
    by_cases ne : i = j
    · rw [ne]
    obtain ⟨v,h,a,b⟩ := complete ap code p good ne edge
    simpa only [act,a,b] using (ok v h).2 i j trivial

theorem partnerAxis {c : I → Bool} (a : axis c) : ∀ i, ∃ j, i ≠ j ∧ link c i j := by
  rintro ⟨x,y⟩
  rcases a with rfl|rfl
  · exact ⟨(x,!y),by cases x <;> cases y <;> decide,rfl⟩
  · exact ⟨(!x,y),by cases x <;> cases y <;> decide,rfl⟩

def mix (c : I → Bool) (x y : I) (k : I) := if c k then x else y

def stable (W : Policy T D) :=
  ∀ t q, W t q → ∀ c, axis c → ∀ x y, W t (image (mix c x y) q)

theorem moveOfStable (p : covers W V) (s : stable W) : moves W V := by
  intro t q w u z i j ne x y
  obtain ⟨c,ac,n⟩ : ∃ c, axis c ∧ c i ≠ c j := by
    by_cases a : i.1 = j.1
    · exact ⟨Prod.snd,Or.inr rfl,fun h => ne (Prod.ext a h)⟩
    · exact ⟨Prod.fst,Or.inl rfl,a⟩
  have go (x' y' : I) : fits (V t) q u (mix c x' y') :=
    p t _ (s t q w c ac x' y') _ ⟨u,z,rfl⟩
  cases a : c i <;> cases b : c j
  · exact False.elim (n (a.trans b.symm))
  · exact ⟨_,by simp [mix,a],by simp [mix,b],go y x⟩
  · exact ⟨_,by simp [mix,a],by simp [mix,b],go x y⟩
  · exact False.elim (n (a.trans b.symm))

theorem imageFixed {q : Test D} (constant : ∀ u, q u → ∀ i j, u i = u j)
    (m : I → I) : image m q = q := by
  have fixed (x) (h : q x) : pull m x = x := funext fun i => constant x h (m i) i
  funext u
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    rw [fixed v h]; exact h
  · exact fun h => ⟨u,h,fixed u h⟩

theorem imageEqual (C : D → Prop) (c d : I → Bool) {x y} (eq : d x = d y) :
    image (mix c x y) (option C (link d)) = option C full := by
  funext u
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    have k (i) : v (mix c x y i) = v y := by
      unfold mix
      split
      · exact h.2 x y eq
      · rfl
    exact ⟨fun i => h.1 _,fun i j _ => (k i).trans (k j).symm⟩
  · intro h
    exact ⟨u,⟨h.1,fun i j _ => h.2 i j trivial⟩,funext fun i => h.2 _ i trivial⟩

theorem imageDistinct (C : D → Prop) (c d : I → Bool) (ac : axis c) {x y} (ne : d x ≠ d y) :
    image (mix c x y) (option C (link d)) = option C (link c) := by
  funext u
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    refine ⟨fun i => h.1 _,?_⟩
    intro i j e
    unfold link at e
    simp only [pull,mix,e]
  · intro h
    let v := fun k => if d k = d x then u (true,true) else u (false,false)
    refine ⟨v,⟨?_,?_⟩,?_⟩
    · intro i
      dsimp [v]
      split <;> exact h.1 _
    · intro i j e
      unfold link at e
      simp only [v,e]
    · funext i
      have hi : c (true,true) = true := by rcases ac with rfl|rfl <;> rfl
      have lo : c (false,false) = false := by rcases ac with rfl|rfl <;> rfl
      cases e : c i
      · simpa only [pull,mix,e,Bool.false_eq_true,if_false,v,if_neg (Ne.symm ne)]
          using h.2 (false,false) i (lo.trans e.symm)
      · simpa only [pull,mix,e,if_true,v] using h.2 (true,true) i (hi.trans e.symm)

variable (bot : D) (C : D → Prop)

def one (x : D) : Test D := fun u => u = diag bot ∨ u = diag x
def small (q : Test D) :=
  (∃ x, C x ∧ x ≠ bot ∧ q = one bot x) ∨ ∃ c, axis c ∧ q = option C (link c)
def big (q : Test D) := small bot C q ∨ q = option C full

theorem bigStable {q : Test D} (w : big bot C q) {c} (a : axis c) (x y) :
    big bot C (image (mix c x y) q) := by
  rcases w with ((⟨z,m,n,rfl⟩|⟨d,l,rfl⟩)|rfl)
  · have k : ∀ u, one bot z u → ∀ i j, u i = u j := by
      rintro u (rfl|rfl) i j <;> rfl
    rw [imageFixed k]
    exact Or.inl (Or.inl ⟨z,m,n,rfl⟩)
  · by_cases e : d x = d y
    · rw [imageEqual C c d e]
      exact Or.inr rfl
    · rw [imageDistinct C c d a e]
      exact Or.inl (Or.inr ⟨c,a,rfl⟩)
  · rw [imageFixed (q := option C full) (fun _ h i j => h.2 i j trivial)]
    exact Or.inr rfl

theorem bigCover (zero : C bot) (color : ∃ y, C y ∧ y ≠ bot) {q : Test D} (w : big bot C q) {u} (h : q u) :
    ∃ r, small bot C r ∧ r u ∧ ∀ z, r z → q z := by
  rcases w with m|rfl
  · exact ⟨q,m,h,fun _ a => a⟩
  · let i : I := (true,true)
    have eq : u = diag (u i) := funext fun j => h.2 j i trivial
    obtain ⟨y,m,n,b⟩ : ∃ y, C y ∧ y ≠ bot ∧ one bot y u := by
      by_cases p : u i = bot
      · obtain ⟨y,m,n⟩ := color
        exact ⟨y,m,n,Or.inl (eq.trans (congrArg diag p))⟩
      · exact ⟨u i,h.1 i,p,Or.inr eq⟩
    refine ⟨one bot y,Or.inl ⟨y,m,n,rfl⟩,b,?_⟩
    · rintro z (rfl|rfl)
      · exact ⟨fun _ => zero,fun _ _ _ => rfl⟩
      · exact ⟨fun _ => m,fun _ _ _ => rfl⟩

/-- A guard specifies a set of alternative diagonal witnesses. Taking
the total guard recovers the unrestricted bottom-containing policy. -/
def guarded (g : D → Prop) (q : Test D) :=
  q (diag bot) ∧ ∃ x, g x ∧ q (diag x)

def tagOK (w v : Test D → Prop) :=
  (w = big bot C ∧ (v = small bot C ∨ v = w)) ∨
  (w = (fun q => q = option C full) ∧ v = w) ∨
  (∃ g, w = guarded bot g ∧ v = w)

theorem instances (zero : C bot) (color : ∃ y, C y ∧ y ≠ bot) (valid : ∀ t, tagOK bot C (W t) (V t)) :
    covers W V ∧ moves W V := by
  have p : covers W V := by
    intro t q w u h
    have same (e : V t = W t) : ∃ r, V t r ∧ r u ∧ ∀ z, r z → q z :=
      ⟨q,e.symm ▸ w,h,fun _ k => k⟩
    rcases valid t with ⟨a,b|b⟩|⟨_,e⟩|⟨_,_,e⟩
    · rw [a] at w
      rw [b]
      exact bigCover bot C zero color w h
    · exact same b
    · exact same e
    · exact same e
  refine ⟨p,moveOfStable p ?_⟩
  intro t q w c a x y
  rcases valid t with ⟨b,_⟩|⟨b,_⟩|⟨g,b,_⟩ <;> rw [b] at w ⊢
  · exact bigStable bot C w a x y
  · change q = option C full at w
    subst q
    exact imageFixed (q := option C full) (fun _ h i j => h.2 i j trivial) _
  · obtain ⟨h,z,k,l⟩ := w
    exact ⟨⟨_,h,rfl⟩,z,k,_,l,rfl⟩


/-- Abstract the two key observations by predicates that isolate
different colors within C. The second function is the tested slice of K. -/
theorem silent {a b : D} {ka kb : D → Prop} (zero : C bot)
    (ca : C a) (cb : C b) (na : a ≠ bot) (nb : b ≠ bot) (ab : a ≠ b)
    (only : ∀ x, C x → x ≠ bot → x = a ∨ x = b)
    (keyA : ∀ x, C x → ka x → x = a) (keyB : ∀ x, C x → kb x → x = b)
    {q : Test D} (w : small bot C q) {h f : I → D → D}
    (step : ∀ u, q u → q (fun j => h j (u j)))
    (slice : ∀ u, q u → option C full (fun j => f j (u j)))
    (i : I) (ha : kb (h i a)) (hb : ka (h i b))
    (fa : ka (f i a)) (fb : kb (f i b)) : False := by
  rcases w with ⟨x,c,n,rfl⟩|⟨d,axisD,rfl⟩
  · have k := step (diag x) (Or.inr rfl)
    have values : h i x = bot ∨ h i x = x := by
      rcases k with k|k
      · exact Or.inl (congrFun k i)
      · exact Or.inr (congrFun k i)
    have hx : C (h i x) := by
      rcases values with v|v
      · rw [v]; exact zero
      · rw [v]; exact c
    rcases only x c n with xa|xb
    · subst x
      have eq := keyB _ hx ha
      exact values.elim (fun v => nb (eq.symm.trans v)) (fun v => ab (v.symm.trans eq))
    · subst x
      have eq := keyA _ hx hb
      exact values.elim (fun v => na (eq.symm.trans v)) (fun v => ab (eq.symm.trans v))
  · have fixes (x) (cx : C x) (p : D → Prop) (atI : p (f i x))
        (unique : ∀ y, C y → p y → y = x) (j) : f j x = x := by
      have z := slice (diag x) ⟨fun _ => cx,fun _ _ _ => rfl⟩
      exact (z.2 j i trivial).trans (unique _ (z.1 i) atI)
    let u := fun j => if d j then a else b
    have pass : option C (link d) u := by
      constructor
      · intro j
        unfold u
        split
        · exact ca
        · exact cb
      · intro j k e
        unfold link at e
        simp only [u,e]
    have z := (slice u pass).2 (true,true) (false,false) trivial
    have t : d (true,true) = true := by rcases axisD with rfl|rfl <;> rfl
    have l : d (false,false) = false := by rcases axisD with rfl|rfl <;> rfl
    apply ab
    simpa [u,t,l,fixes a ca ka fa keyA,fixes b cb kb fb keyB] using z

end F17.UnsafeGuard.Shared
