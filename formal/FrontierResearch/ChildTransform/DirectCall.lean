import FrontierResearch.ChildTransform.Head

/-! Direct calls at the word carrier. The typing below uses the repository's
    System F syntax. The second part checks the three unary tests abstractly.
    It takes the normal-form facts and typing transfers as explicit hypotheses.
    It is not a mechanization of the binary transfers or the whole exclusion. -/
namespace F17.ChildTransform.DirectCall
open Tm F17.Stream PositiveEncoding

/-- The call has type ∀A.N→A→K(A)→N→A and may use the handler arbitrarily. -/
def step (q d : Tm) : Tm :=
  lam N (gen (lam (.var 0) (lam handlerTy
    (app (app (app (inst (var 0) N) (useAt q 0)) (useAt d 0)) (var 2)))))

theorem stepTyped {q d : Tm} (hq : Has 0 [] q (param (.var 0)))
    (hd : Has 0 [] d (param W)) : Has 0 [] (step q d) (.arr N N) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ _
  have k : handlerTy.ok 1 := nOK.2.1
  have l : Has 1 [handlerTy,.var 0,N] (var 0) handlerTy := .var rfl
  have call : Has 1 [handlerTy,.var 0,N] (useAt q 0) (.arr N (.var 0)) :=
    .app (.app (.app (.inst ((more hq).append _) a) (.var rfl)) (.var rfl)) (.var rfl)
  have read : Has 1 [handlerTy,.var 0,N] (useAt d 0) (.arr N W) :=
    .app (.app (.app (.inst ((more hd).append _) a) (.var rfl)) (.var rfl)) (.var rfl)
  exact .lam nOK (.gen (.lam a (.lam k (.app (.app (.app (.inst l (larger nOK))
    call) read) (.var rfl)))))

/-- Open the four binders in the ambient context [l, b, n]. -/
theorem stepBody {q d : Tm} (hq : Has 0 [] q (param (.var 0)))
    (hd : Has 0 [] d (param W)) :
    Conv (body (step q d))
      (app (app (app (inst (var 0) N) (useAt q 0)) (useAt d 0)) (var 2)) := by
  unfold body step
  refine Conv.trans (.app (.app (.inst _ (.beta _ _ _)) .refl) .refl) ?_
  refine Conv.trans (.app (.app (.betaTy _ _) .refl) .refl) ?_
  refine Conv.trans (.app (.beta _ _ _) .refl) ?_
  refine Conv.trans (.beta _ _ _) ?_
  simp only [useAt, Tm.put, Tm.putTy, F17.Stream.subst hq, F17.Stream.subst hd,
    (typeFree hq).2, (typeFree hd).2]
  exact .refl

/-- Genuine syntactic exclusions for two of the three possible outer heads. -/
theorem remaining {s h z : Tm} (q : Case N N z s h) :
    (¬ Conv (body s) (var 1)) ∧ ∀ m, ChildHead m → ¬ Conv (body s) m :=
  ⟨notBase ⟨q.step,q.choose,q.next⟩,fun _ p => notChild q p⟩

namespace Tests

-- Free atoms in the ambient contexts. These are names, not bound indices.
def A := Ty.var 0
def Z := Ty.var 1
def X (i : Nat) := Ty.var (i+2)

/-- The sets of open terms at each sort are abstract. In particular calls
    and readers need not range over all set-theoretic functions. -/
structure Model where
  val : Ty → Type
  handler : Ty → Type
  call : Ty → Ty → Type
  reader : Ty → Type
  word : Type
  child : Type
  applyN : child → (B : Ty) → val B → handler B → val B
  applyK : {B : Ty} → handler B → (Y : Ty) → call Y B → reader Y → val Y → val B
  applyR : {Y B : Ty} → call Y B → val Y → val B
  applyD : {Y : Ty} → reader Y → val Y → word
  wordAt : word → (Y : Ty) → (val Y → Prop) → Prop
  inert : (Y : Ty) → val Y → Prop
  fresh : Nat → handler A → Prop
  n : child
  b : val A
  k : handler A
  e : val Z
  x : (i : Nat) → val (X i)
  base : (i : Nat) → call (X i) A
  data : (i : Nat) → reader (X i)

namespace Model
variable (m : Model)

def t := m.applyN m.n A m.b m.k
def g (i : Nat) := m.applyK m.k (X i) (m.base i) (m.data i) (m.x i)
def S (v : m.val A) := v ≠ m.t
def cut (i : Nat) (v : m.val A) := m.S v ∧ v ≠ m.g i
def U (v : m.val Z) := v ≠ m.e
def T (i : Nat) (v : m.val A) := v ≠ m.g i

abbrev Policy := (Y : Ty) → (m.val Y → Prop) → Prop
def other (Y : Ty) (H : m.val Y → Prop) :=
  Y ≠ A ∧ Y ≠ Z ∧ ∀ y, m.inert Y y → H y

inductive Reduced : m.Policy where
  | keep {Y H} : m.other Y H → Reduced Y H
  | atZ : Reduced Z m.U
  | atA (i) : Reduced A (m.cut i)

inductive Full : m.Policy where
  | kept {Y H} : m.Reduced Y H → Full Y H
  | atA : Full A m.S

inductive Third (i : Nat) : m.Policy where
  | keep {Y H} : m.other Y H → Y ≠ X i → Third i Y H
  | atZ : Third i Z (fun _ => True)
  | atA : Third i A (m.T i)
  | total : Third i A (fun _ => True)

def wordOK (P : m.Policy) (w : m.word) :=
  ∀ Y H, P Y H → m.wordAt w Y H

def handlerOK (P : m.Policy) {B} (H : m.val B → Prop) (l : m.handler B) :=
  ∀ Y J, P Y J → ∀ r d y, J y →
    (∀ v, J v → H (m.applyR r v)) →
    (∀ v, J v → m.wordOK P (m.applyD d v)) →
    H (m.applyK l Y r d y)

def childOK (P : m.Policy) (n : m.child) :=
  ∀ Y H, P Y H → ∀ u l, H u → m.handlerOK P H l → H (m.applyN n Y u l)

/-- Syntactic facts used by the unary argument. The last two fields
    express the subterm test at the two exceptional hidden types. -/
structure Facts : Prop where
  baseGood : m.b ≠ m.t
  baseOther : ∀ i, m.b ≠ m.g i
  kOther : ∀ Y r d y, m.applyK m.k Y r d y ≠ m.t
  kIndex : ∀ i Y r d y, m.applyK m.k Y r d y = m.g i → Y = X i
  nOther : ∀ i u l, m.applyN m.n A u l ≠ m.g i
  nMatch : ∀ u l, m.applyN m.n A u l = m.t → l = m.k
  nAway : ∀ Y, Y ≠ A → ∀ u l, m.inert Y (m.applyN m.n Y u l)
  nAtZ : ∀ u l, m.applyN m.n Z u l ≠ m.e
  baseCall : ∀ i v, m.applyR (m.base i) v = m.b
  dataWord : ∀ i v, m.wordOK m.Reduced (m.applyD (m.data i) v)
  insertS : ∀ w, m.wordAt w A m.S
  allThird : ∀ i w, m.wordOK (m.Third i) w
  finite : ∀ u l, ∃ i, m.fresh i l ∧ u ≠ m.g i
  atA : ∀ i (r : m.call A A) v y, m.applyR r v = m.g i →
    m.applyR r y ≠ m.g i → v = m.b ∨ v = m.g i
  atZ : ∀ i (r : m.call Z A) v y, m.applyR r v = m.g i → m.applyR r y = m.g i

/-- Isolate the three uses of the typing argument. The first is obtained
    from h on a,f and the open successor law, the second by typing s, the
    third by typing L with no free occurrence of the removed atom or names. -/
structure Transfers (sn : m.child) : Prop where
  reflect : m.childOK m.Full sn → m.childOK m.Full m.n
  step : m.childOK m.Reduced m.n → m.childOK m.Reduced sn
  localTyping : ∀ i l, m.fresh i l → m.childOK (m.Third i) m.n →
    m.handlerOK (m.Third i) (m.T i) m.k → m.handlerOK (m.Third i) (m.T i) l

variable {m} (p : m.Facts)

theorem wordRestore {w} (h : m.wordOK m.Reduced w) (p : m.Facts) :
    m.wordOK m.Full w := by
  intro Y H c
  cases c with
  | kept a => exact h _ _ a
  | atA => exact p.insertS w

theorem restrictHandler {B H l} (h : m.handlerOK m.Full (B := B) H l)
    (p : m.Facts) : m.handlerOK m.Reduced H l := by
  intro Y J a r d y jy cr cd
  exact h Y J (.kept a) r d y jy cr fun v jv => wordRestore (cd v jv) p

include p

theorem nFails : ¬ m.childOK m.Full m.n := by
  intro h
  exact h A m.S .atA m.b m.k p.baseGood
    (fun Y _ _ r d y _ _ _ => p.kOther Y r d y) rfl

theorem kFails (i) : ¬ m.handlerOK m.Reduced (m.cut i) m.k := by
  intro h
  have all : m.other (X i) (fun _ => True) := by
    refine ⟨?_,?_,fun _ _ => trivial⟩ <;> simp [X,A,Z]
  have bad := h _ _ (.keep all) (m.base i) (m.data i) (m.x i) trivial
    (fun v _ => by rw [p.baseCall]; exact ⟨p.baseGood,p.baseOther i⟩)
    (fun v _ => p.dataWord i v)
  exact bad.2 rfl

theorem nReduced : m.childOK m.Reduced m.n := by
  intro Y H a u l _ hl
  cases a with
  | keep q => exact q.2.2 _ (p.nAway _ q.1 u l)
  | atZ => exact p.nAtZ u l
  | atA i =>
    refine ⟨fun e => ?_,p.nOther i u l⟩
    rw [p.nMatch _ _ e] at hl
    exact kFails p i hl

theorem nThird (i) : m.childOK (m.Third i) m.n := by
  intro Y H a u l _ _
  cases a with
  | keep q _ => exact q.2.2 _ (p.nAway _ q.1 u l)
  | atZ => trivial
  | atA => exact p.nOther i u l
  | total => trivial

theorem kThird (i) : m.handlerOK (m.Third i) (m.T i) m.k := by
  intro Y H a r d y _ _ _ e
  have eq := p.kIndex i Y r d y e
  cases a with
  | keep _ h => exact h eq
  | atA | total => simp [X,A] at eq
  | atZ => simp [X,Z] at eq

variable {sn : m.child} (tr : m.Transfers sn)

include tr in
theorem firstAnswer :
    ∃ u l, m.S u ∧ m.handlerOK m.Full m.S l ∧ m.applyN sn A u l = m.t := by
  apply Classical.byContradiction
  intro h
  apply nFails p
  apply tr.reflect
  intro Y H a u l hu hl
  cases a with
  | kept c => exact tr.step (nReduced p) Y H c u l hu (restrictHandler hl p)
  | atA => exact fun e => h ⟨u,l,hu,hl,e⟩

/-- If the hidden type is retained, the same arguments still witness failure.
    At A and Z replacement may add inputs, so the subterm facts matter. -/
theorem locate {i Y H r d y l} (ok : m.handlerOK (m.Third i) (m.T i) l)
    (a : m.Reduced Y H) (hy : H y)
    (hr : ∀ v, H v → m.cut i (m.applyR r v))
    (e : m.applyK l Y r d y = m.g i) : Y = X i := by
  apply Classical.byContradiction
  intro ne
  cases a with
  | keep other =>
    exact ok _ _ (.keep other ne) r d y hy (fun v hv => (hr v hv).2)
      (fun _ _ => p.allThird _ _) e
  | atA j =>
    by_cases he : y = m.g i
    · apply ok _ _ .total r d y trivial _ (fun _ _ => p.allThird _ _) e
      intro v _ eq
      rcases p.atA i r v y eq (hr y hy).2 with h|h
      · subst v
        exact (hr _ ⟨p.baseGood,p.baseOther j⟩).2 eq
      · rw [h,← he] at eq
        exact (hr _ hy).2 (eq.trans he)
    apply ok _ _ .atA r d y he _ (fun _ _ => p.allThird _ _) e
    intro v hv eq
    rcases p.atA i r v y eq (hr y hy).2 with h|h
    · subst v
      exact (hr _ ⟨p.baseGood,p.baseOther j⟩).2 eq
    · exact hv h
  | atZ =>
    apply ok _ _ .atZ r d y trivial _ (fun _ _ => p.allThird _ _) e
    intro v _ eq
    exact (hr y hy).2 (p.atZ i r v y eq)

def second (i : Nat) (l : m.handler A) :=
  ∃ r d y, m.applyK l (X i) r d y = m.g i ∧ m.applyR r y ≠ m.g i

include tr in
theorem secondAnswer {u l} (hu : m.S u) (hl : m.handlerOK m.Full m.S l)
    (e : m.applyN sn A u l = m.t) : ∃ i, m.fresh i l ∧ m.second i l := by
  obtain ⟨i,fresh,other⟩ := p.finite u l
  refine ⟨i,fresh,?_⟩
  apply Classical.byContradiction
  intro no
  have good := tr.localTyping i l fresh (nThird p i) (kThird p i)
  have bad : ¬ m.handlerOK m.Reduced (m.cut i) l := by
    intro ok
    exact (tr.step (nReduced p) _ _ (.atA i) u l ⟨hu,other⟩ ok).1 e
  apply bad
  intro Y H a r d y hy hr hd
  refine ⟨hl Y H (.kept a) r d y hy (fun v h => (hr v h).1)
    (fun v h => wordRestore (hd v h) p),?_⟩
  intro hit
  have eq := locate p good a hy hr hit
  subst Y
  exact no ⟨r,d,y,hit,(hr y hy).2⟩

/-- Applies to any hidden V, including V = A. No condition is placed on
    how the recursive call, reader or hidden value are computed. -/
def Outer (sn : m.child) :=
  ∀ u l, ∃ V r d y, m.applyN sn A u l = m.applyK l V r d y

include tr in
theorem sameHandler (outer : m.Outer sn) :
    ∃ l i, m.fresh i l ∧
      (∃ V r d y, m.applyK l V r d y = m.t) ∧ m.second i l := by
  obtain ⟨u,l,hu,hl,e⟩ := firstAnswer p tr
  obtain ⟨V,r,d,y,v⟩ := outer u l
  obtain ⟨i,fresh,h⟩ := secondAnswer p tr hu hl e
  exact ⟨l,i,fresh,⟨V,r,d,y,v.symm.trans e⟩,h⟩

end Model

/-! Consistency control for the abstract lemma. Use natural numbers as
    answers with b = 0, t = 1 and g i = i + 2. This structure is not System F.
    It can branch on the hidden type, so the binary transfers need not hold. -/
namespace Control

def reply (l : Bool) (Y : Ty) (r : Nat) : Nat :=
  match Y with
  | .var 0 => if l then r else 0
  | .var (i+2) => i+2
  | _ => 0

abbrev toy : Model where
  val _ := Nat
  handler _ := Bool
  call _ _ := Nat
  reader _ := Unit
  word := Unit
  child := Bool
  applyN c B _ l := if B = A ∧ c = l then 1 else 0
  applyK l Y r _ _ := reply l Y r
  applyR r _ := r
  applyD _ _ := ()
  wordAt _ _ _ := True
  inert _ x := x = 0
  fresh _ _ := True
  n := false
  b := 0
  k := false
  e := 1
  x _ := 0
  base _ := 0
  data _ := ()

theorem facts : toy.Facts where
  baseGood := by change (0 : Nat) ≠ 1; decide
  baseOther i := by change 0 ≠ i+2; omega
  kOther Y r _ _ := by
    change reply false Y r ≠ 1
    unfold reply
    split <;> simp <;> omega
  kIndex i Y r _ _ eq := by
    change reply false Y r = i+2 at eq
    unfold reply at eq
    split at eq <;> simp_all [X] <;> omega
  nOther i u l := by
    change (if A = A ∧ false = l then 1 else 0) ≠ i+2
    split <;> omega
  nMatch u l eq := by
    change (if A = A ∧ false = l then 1 else 0) = 1 at eq
    exact (show false = l by simpa using eq).symm
  nAway Y h u l := by
    change (if Y = A ∧ false = l then 1 else 0) = 0
    simp [h]
  nAtZ u l := by
    change (if Z = A ∧ false = l then 1 else 0) ≠ 1
    simp [Z,A]
  baseCall _ _ := rfl
  dataWord _ _ _ _ _ := trivial
  insertS _ := trivial
  allThird _ _ _ _ _ := trivial
  finite u _ := ⟨u,trivial,Nat.ne_of_lt (Nat.lt_succ_of_le (Nat.le_succ u))⟩
  atA _ _ _ _ h n := False.elim (n h)
  atZ _ _ _ _ h := h

theorem follows {P : toy.Policy} {H : toy.val A → Prop} (l : toy.handler A)
    (ok : toy.handlerOK P H toy.k) : toy.handlerOK P H l := by
  intro Y J c r d y hy hr hd
  have h := ok _ _ c r d y hy hr hd
  change H (reply false Y r) at h
  change H (reply l Y r)
  by_cases e : Y = A
  · subst Y
    cases l
    · exact h
    · exact hr y hy
  · have eq : reply l Y r = reply false Y r := by
      unfold reply
      split <;> first | rfl | exact False.elim (e rfl)
    exact eq.symm ▸ h

theorem transfers : toy.Transfers true where
  reflect h := by
    have k : toy.handlerOK toy.Full toy.S toy.k :=
      fun Y _ _ r d y _ _ _ => facts.kOther Y r d y
    exact False.elim (h _ _ .atA toy.b true facts.baseGood (follows true k) rfl)
  step _ := by
    intro Y H c u l _ hl
    cases c with
    | keep h =>
      apply h.2.2
      change (if Y = A ∧ true = l then 1 else 0) = 0
      simp [h.1]
    | atZ =>
      change (if Z = A ∧ true = l then 1 else 0) ≠ 1
      simp [Z,A]
    | atA i =>
      have all : toy.other (X i) (fun _ => True) := by
        refine ⟨?_,?_,fun _ _ => trivial⟩ <;> simp [X,A,Z]
      have bad := hl _ _ (.keep all) (toy.base i) (toy.data i) (toy.x i) trivial
        (fun v _ => ⟨facts.baseGood,facts.baseOther i⟩) (fun v _ => facts.dataWord i v)
      exact False.elim (bad.2 rfl)
  localTyping _ l _ _ ok := follows l ok

theorem outer : toy.Outer true := by
  intro u l
  refine ⟨A,1,(),0,?_⟩
  cases l <;> rfl

theorem inhabited :
    ∃ (m : Model) (sn : m.child), m.Facts ∧ m.Transfers sn ∧ m.Outer sn :=
  ⟨toy,true,facts,transfers,outer⟩

end Control

end Tests
end F17.ChildTransform.DirectCall
