# cert/Shadow.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import AllPasses
open F17 FirstPass
namespace Cut17.Numbered.Shadow
set_option maxHeartbeats 1800000

/-- The test only requires literal agreement at a bare future input.
    A compound can never be used as the bare argument of such a test. -/
def Preserves (cut : Nat) (a b : A) := ∀ y, cut ≤ y → full a = .ext y → b = .ext y
def Parallel (cut : Nat) (s t : Env) := ∀ i, Preserves cut (s i) (t i)
theorem under {cut s t a b} (h : Parallel cut s t) (e : Preserves cut a b) :
    Parallel cut (add s a) (add t b) := by
  rintro (_|i)
  · exact e
  · exact h i

theorem atType {cut s t} (h : Parallel cut s t) (d : Ty) :
    Preserves cut (at0 s d) (at0 t d) := by
  cases d with
  | var i => simpa [at0,FirstPass.read] using h i
  | _ => intro y _ eq; cases eq

/-- A second typing of the very same closure. The gate becomes
    transparent in this typing and the reference rule remembers both
    the real type and its image. No shadow reduction is assumed. -/
inductive HasView (cut : Nat) (R : Nat → A → A → Prop) : V → A → Prop where
  | ref {i a b} : R i a b → HasView cut R (.ref i a) b
  | code {n g m d s t e} : Has n g m d → Safe t → Parallel cut s t →
      (∀ i a, g[i]? = some a → HasView cut R (e i) (at0 t a)) →
      HasView cut R (.code m s e) (at0 t d)
  | gate {d s t x a} : HasView cut R x a → HasView cut R (.gate d s t x) a

/-- Casts of the given run have no effect in the second typing.
    Any ordinary pending applications after them still have to type. -/
inductive End (cut : Nat) (R : Nat → A → A → Prop) : A → Fs → A → Prop where
  | nil {a} : End cut R a [] a
  | up {i a l z} : End cut R a l z → End cut R a (.up i::l) z
  | down {i a l z} : End cut R a l z → End cut R a (.down i::l) z
  | arg {a b x l z} : HasView cut R x a → End cut R b l z → End cut R (.arr a b) (.arg x::l) z
  | inst {d a b l z} : FirstPass.ok 0 b → Preserves cut a b → End cut R (plug 0 b d) l z →
      End cut R (.all d) (.inst a::l) z

variable {cut : Nat} {R : Nat → A → A → Prop}

theorem turn {a b l u t z} (e : Turn a b l u) (h : End cut R t l z) :
    End cut R t u z := by
  cases e with
  | keep => exact h
  | down => exact .down h
  | up => exact .up h
  | cancel => cases h; assumption

theorem cross {d s t n l j u z a} (h : Jump d s t n l j u) (e : End cut R a l z) :
    End cut R a u z := by
  induction h generalizing a with
  | done w => exact turn w e
  | arr _ ih =>
    cases e with | arg v rest => exact .arg (.gate v) (ih rest)
  | all _ ih =>
    cases e with | inst o p rest => exact .inst o p (ih rest)

theorem step {v l x u a z} (h : Local v l x u)
    (wt : HasView cut R v a) (out : End cut R a l z) : ∃ b, HasView cut R x b ∧ End cut R b u z := by
  cases h with
  | fetch =>
    cases wt with | code ty _ _ env => cases ty with | var e => exact ⟨_,env _ _ e,out⟩
  | app =>
    cases wt with | code ty o p env =>
      cases ty with | app f x => exact ⟨_,.code f o p env,.arg (.code x o p env) out⟩
  | inst =>
    cases wt with | code ty o p env =>
      cases ty with
      | inst f _ =>
        rw [instRead,at0,← openRead o] at out
        exact ⟨_,.code f o p env,.inst (well o 0 _) (atType p _) out⟩
  | lam =>
    cases wt with | code ty o p env =>
      cases ty with
      | lam _ body =>
        cases out with
        | arg w tail =>
          refine ⟨_,.code body o p ?_,tail⟩
          intro i a e
          cases i with
          | zero => simp at e; subst a; exact w
          | succ i => exact env i a e
  | gen =>
    cases wt with | @code n g m d s t e ty o p env =>
      cases ty with
      | gen body =>
        cases out with
        | inst good compat tail =>
          rw [openRead o] at tail
          refine ⟨_,.code body (push o good) (under p compat) ?_,tail⟩
          intro i b h
          rw [List.getElem?_map] at h
          cases eq : g[i]? with
          | none => simp [eq] at h
          | some t =>
            simp [eq] at h
            subst b
            rw [at0,liftRead]
            exact env i t eq

theorem sameRun {v l n j x u a z} (r : Exec v l n j x u)
    (w : HasView cut R v a) (h : End cut R a l z) : ∃ b, HasView cut R x b ∧ End cut R b u z := by
  induction r generalizing a with
  | done => exact ⟨_,w,h⟩
  | step _ mv _ ih =>
    obtain ⟨_,b,t⟩ := step mv w h
    exact ih b t
  | gate _ jp _ ih =>
    cases w with | gate sub => exact ih sub (cross jp h)

theorem weaken {R' : Nat → A → A → Prop} {v a} (w : HasView cut R v a)
    (h : ∀ i t b, R i t b → R' i t b) : HasView cut R' v a := by
  induction w with
  | ref e => exact .ref (h _ _ _ e)
  | code ty ok par _ ih => exact .code ty ok par ih
  | gate _ ih => exact .gate ih

def Offer (j : Nat) (d : Ty) (s : Env) (R : Nat → A → A → Prop) (i : Nat) (t b : A) :=
  R i t b ∨ Intro s j d i b

theorem input {s a j d} (safe : Safe a) (off : ∀ i b t, Intro a j d i b → R i t b) :
    End cut R (at0 a d) (enter s j d) (tip a j d) := by
  induction d generalizing s j a with
  | var i => simp only [at0,FirstPass.read,Nat.not_lt_zero,if_false,Nat.sub_zero,enter,tip]; exact .nil
  | arr x y _ ih => exact .arg (.ref (off _ _ _ .now)) (ih safe (fun _ _ _ p => off _ _ _ (.arr p)))
  | all d ih =>
    refine .inst (b:=.ext j) trivial (fun _ _ e => e) ?_
    rw [openRead safe]
    exact ih (push safe (a:=.ext _) trivial) (fun _ _ _ p => off _ _ _ (.all p))

theorem finish {l a b} (h : End cut R a l b) (e : drop l = []) : a = b := by
  induction h with
  | nil => rfl
  | up _ ih | down _ ih => exact ih e
  | _ => cases e

/-- Delete the cast tail only after walking the actual written
    eliminations. Every delivered future operand has to stay literal. -/
theorem output {p c d j s l z a b} (walk : Transfers p c d j s l z)
    (safe : Safe a) (le : cut ≤ j) (h : End cut R (at0 a d) l b) :
    tip a j d = b ∧ ∀ k u g w x, Pick (showEnv s) d (drop l) k u g w →
      l[k]? = some (F.arg x) → HasView cut R x (at0 (through a (enter a j d) k) u) := by
  induction walk generalizing a with
  | terminal nil eq =>
    simp only [at0,FirstPass.read,Nat.not_lt_zero,if_false,Nat.sub_zero] at h
    exact ⟨finish h nil,fun _ _ _ _ _ pick => by cases pick⟩
  | arg _ ih =>
    cases h with
    | arg w rest =>
      obtain ⟨res,args⟩ := ih safe (by omega) rest
      refine ⟨res,?_⟩
      intro k u g y x pick atK
      cases pick with
      | here => simp at atK; subst x; exact w
      | later pick => exact args _ _ _ _ _ pick atK
  | @inst d j s a l z fresh parity sub ih =>
    cases h with
    | @inst _ _ b _ _ o eq rest =>
      have same := eq j le fresh
      subst b
      rw [openRead safe] at rest
      obtain ⟨res,args⟩ := ih (push safe o) (by omega) rest
      refine ⟨res,?_⟩
      intro k u g y x pick atK
      simp only [drop] at pick
      cases pick with
      | all _ pick =>
        rw [← pushEnv] at pick
        exact args _ _ _ _ _ pick atK

def Agree (s t : Env) (j : Nat) : Ty → Prop
  | .var i => s i = t i
  | .arr a b => Agree s t j a ∧ Agree s t (j+1) b
  | .all b => Agree (add s (.ext j)) (add t (.ext j)) (j+1) b

theorem exchange {s t j d} (h : Agree s t j d) : Agree t s j d := by
  induction d generalizing s t j with
  | var => exact Eq.symm h
  | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ ih => exact ih h

theorem reindex {d a b i} (e : Agree a b i d) {a' b' : Env}
    (f : ∀ k, a k = b k → a' k = b' k) (j : Nat) : Agree a' b' j d := by
  induction d generalizing a b i a' b' j with
  | var k => exact f k e
  | arr x y ih jh => exact ⟨ih e.1 f _,jh e.2 f _⟩
  | all x ih =>
    apply ih (a:=add a (.ext i)) (b:=add b (.ext i)) (i:=i+1) e
    rintro (_|k)
    · exact fun _ => rfl
    · exact f k

theorem assemble {p c d j r l z a b} (walk : Transfers p c d j r l z)
    (eq : tip a j d = tip b j d)
    (args : ∀ k u g w, Pick (showEnv r) d (drop l) k u g w →
      Agree (through b (enter b j d) k) (through a (enter a j d) k) (j+width d) u) :
    Agree a b j d := by
  induction walk generalizing a b with
  | terminal => exact eq
  | @arg x d j s u l z _ ih =>
    have left := exchange (args _ _ _ _ .here)
    have shift : j+width (.arr x d) = j+1+width d := by simp only [width]; omega
    rw [shift] at left args
    refine ⟨?_,ih eq (fun k u g w p => args _ _ _ _ (.later p))⟩
    exact reindex left (fun _ h => h) _
  | @inst d j s x l z hit _ _ ih =>
    have shift : j+width (.all d) = j+1+width d := by simp only [width]; omega
    rw [shift] at args
    refine ih eq ?_
    intro k u g w pick
    rw [pushEnv] at pick
    exact args _ _ _ _ (.all (by rw [hit]; trivial) pick)

theorem lookup {l x k} {deck : Deck l} {a : D x} (sel : Selected deck k a) :
    l[k]? = some (F.arg x) := by
  induction sel with
  | here => rfl
  | _ _ ih => exact ih

/-- At a cut the answering old reference gives one declaration.
    Check every terminal under that same declaration. New references
    introduced on descent have their exact declarations by position. -/
theorem recover {t d s r v i j n m past a} {seed : D v}
    (ps : Passes t d s r i j n m past seed)
    (le : cut ≤ j) (sa : Safe a) (aa : Atomic a)
    (bound : ∀ x u h, R x u h → x < j)
    (typed : HasView cut R v (at0 a d)) (fuel : Nat) (size : sizeOf d < fuel) :
    ∃ y, R i (at0 r d) y ∧ ∀ b, Safe b → Atomic b → y = at0 b d → Agree a b j d := by
  induction fuel generalizing d s r v i j n m past a R with
  | zero => omega
  | succ fuel ih =>
    cases ps with
    | @head _ _ _ _ _ _ _ _ _ l _ _ _ _ _ deck _ _ early _ _ _ _ lt _ run _ _ _ data kids =>
      let zero : Ink := ⟨fun _ => false,fun _ => false⟩
      obtain ⟨_,_,_,_,_,⟨z,walk,_⟩,_⟩ :=
        data zero false _ (fun _ _ _ _ _ _ => rfl) (early _ _)
      have view := weaken (R':=Offer j d a R) typed (fun _ _ _ e => Or.inl e)
      obtain ⟨y,head,endAt⟩ := sameRun run.forget view
        (input sa (fun _ _ _ e => Or.inr e))
      cases head with
      | ref ref =>
        rcases ref with old|fresh
        · refine ⟨y,old,?_⟩
          intro b sb ab eq
          subst y
          obtain ⟨term,args⟩ := output walk sb le endAt
          apply assemble walk term.symm
          intro k u g w pick
          have small := Tied.smaller pick
          have wid := (pickAgain pick base).1
          obtain ⟨a',sa',aa',placeA,decl⟩ := FirstPass.place pick a sa aa j
          obtain ⟨b',sb',ab',placeB,_⟩ := FirstPass.place pick b sb ab j
          cases kids k u g w pick with
          | atSlot sel child =>
            have wt := args _ _ _ _ _ pick (lookup sel)
            rw [placeB] at wt
            have fresh : ∀ x c h, Offer j d a R x c h → x < j+width d := by
              intro x c h ok
              rcases ok with older|new
              · have := bound _ _ _ older; omega
              · exact (rangeOf new).2
            obtain ⟨z,answer,agree⟩ := ih child (by omega) sb' ab' fresh wt (by omega)
            rw [placeA,placeB]
            rcases answer with old|new
            · have := bound _ _ _ old; omega
            · exact agree _ sa' aa' (decl _ _ new rfl)
        · have := rangeOf fresh; omega

/-- Mark free atoms introduced since low. A marked name uses a
    private wrapper in the second typing. There is no corresponding
    extra operation in the actual execution. -/
def paint (low : Nat) (p : Ink) (q : Bool) : A → A
  | .idx i => .idx i
  | .ext x => if low ≤ x ∧ q = true then .rx 0 (.ext x) else .ext x
  | .rx i a => paint low p (q ^^ p.bit i) a
  | .arr a b => .arr (paint low p q a) (paint low p q b)
  | .all d => .all (paint low p q d)

def seen (low : Nat) (p : Ink) (q : Bool) (s : Env) : Env := fun i => paint low p q (s i)

theorem paintRead (low p q s k d) :
    paint low p q (FirstPass.read s k d) = FirstPass.read (seen low p q s) k d := by
  induction d generalizing k with
  | var i =>
    simp only [FirstPass.read]
    split <;> rfl
  | _ => simp_all [FirstPass.read,paint]

theorem paintSafe {a k} (h : FirstPass.ok k a) (low p q) :
    FirstPass.ok k (paint low p q a) := by
  induction a generalizing k q with
  | idx => exact h
  | ext => simp only [paint]; split <;> trivial
  | rx i a ih => exact mono (ih (k:=0) h _) (Nat.zero_le _)
  | arr _ _ ih jh => exact ⟨ih h.1 _,jh h.2 _⟩
  | all _ ih => exact ih h _

theorem preserveSafe {s} (h : Safe s) (low p q) : Safe (seen low p q s) :=
  fun i => paintSafe (h i) low p q

theorem preserveAtom {s} (h : Atomic s) (low p q) : Atomic (seen low p q s) := by
  intro i
  suffices f : ∀ a, atom a → ∀ q, atom (paint low p q a) from f _ (h i) _
  intro a
  induction a with
  | ext => intro _ _; simp only [paint]; split <;> trivial
  | rx _ _ ih => exact fun a _ => ih a _
  | _ => intro e; cases e

/-- At a gate only the written free slots must agree. -/
def UsesSlot (d : Ty) (i : Nat) : Prop :=
  let rec go (a : Ty) (k : Nat) : Prop :=
    match a with
    | .var x => x = i+k
    | .arr a b => go a k ∨ go b k
    | .all b => go b (k+1)
  go d 0

theorem incidence {d w i j} (h : UsesSlot d i) (atI : w[i]? = some j) :
    slotAt d w j := by
  suffices f : ∀ d k, UsesSlot.go i d k → slotAt.seen w j d k from f _ _ h
  intro a
  induction a with
  | var x =>
    intro k h
    simp only [UsesSlot.go] at h
    exact ⟨by omega,by rw [show x-k=i by omega];exact atI⟩
  | arr _ _ ih jh => exact fun k e => Or.imp (ih k) (jh k) e
  | all _ ih => exact fun k => ih (k+1)

theorem scopedSlot {d i n} (ok : Ty.ok n d) (h : UsesSlot d i) : i < n := by
  suffices f : ∀ a k, Ty.ok (n+k) a → UsesSlot.go i a k → i < n from f d 0 ok h
  intro a
  induction a with
  | var x => intro k l e; simp only [Ty.ok,UsesSlot.go] at *; omega
  | arr _ _ ih jh => exact fun k e h => Or.elim h (ih k e.1) (jh k e.2)
  | all _ ih => exact fun k => ih (k+1)

theorem congrRead {s t d} (h : ∀ i, UsesSlot d i → s i = t i) : at0 s d = at0 t d := by
  suffices f : ∀ d k, (∀ i, UsesSlot.go i d k → s i = t i) →
      FirstPass.read s k d = FirstPass.read t k d from f d 0 h
  intro a
  induction a with
  | var i =>
    intro k e
    simp only [FirstPass.read]
    split
    · rfl
    · apply e; simp only [UsesSlot.go]; omega
  | arr _ _ ih jh =>
    intro k e
    simp only [FirstPass.read,ih k (fun i h => e i (.inl h)),jh k (fun i h => e i (.inr h))]
  | all _ ih => exact fun k e => congrArg A.all (ih (k+1) e)

def Before (low : Nat) : A → Prop
  | .idx _ => True
  | .ext x => x < low
  | .rx _ a | .all a => Before low a
  | .arr a b => Before low a ∧ Before low b

theorem unchanged {low a} (old : Before low a) (p q) : paint low p q a = full a := by
  induction a generalizing q with
  | idx => rfl
  | ext x => exact if_neg (fun h => Nat.not_le_of_gt old h.1)
  | rx _ _ ih => exact ih old _
  | arr _ _ ih jh => simp only [paint,full,ih old.1,jh old.2]
  | all _ ih => simp only [paint,full,ih old]

def Dated (low keep : Nat) (s t : Env) (w : List Nat) :=
  ∀ i r, w[i]? = some r → r < keep → Before low (s i) ∧ Before low (t i)

def Guard (low keep : Nat) : {v : V} → D v → Prop
  | .ref .., .ref _ => True
  | .code .., .code env => ∀ i, Guard low keep (env i)
  | .gate _ s t _, .gate g _ a => Dated low keep s t g.slots ∧ Guard low keep a

/-- At retained slots use the selected bit. At an omitted slot even
    the entire private type came from before the varied variables. -/
theorem meet {low keep s t d} {g : Tag} {p : Ink} (q : Bool) (al : Aligned s t g.slots)
    (sc : Ty.ok g.slots.length d) (dated : Dated low keep s t g.slots)
    (consistent : ∀ i, keep ≤ i → slotAt d g.slots i → p.bit i = p.gate g.birth) :
    at0 (seen low p (q ^^ p.gate g.birth) s) d = at0 (seen low p q t) d := by
  apply congrRead
  intro i use
  have lt := scopedSlot sc use
  have ix := List.getElem?_eq_getElem lt
  have pair := al i
  rw [ix] at pair
  by_cases old : g.slots[i] < keep
  · obtain ⟨a,b⟩ := dated _ _ ix old
    simp only [seen,unchanged a,unchanged b]
    rcases pair with e|e <;> rw [e] <;> rfl
  · have col := consistent _ (Nat.le_of_not_lt old) (incidence use ix)
    simp only [seen]
    rcases pair with e|e
    · rw [e,paint,col,twice]
    · rw [e,paint,col]

def Originals (low j : Nat) (p : Ink) (x : Nat) (a b : A) :=
  x < j ∧ ∃ q, b = paint low p q a

theorem setup {low keep j v a t hist n m p} {label : D v}
    (f : Forest t n m hist) (col : Coloured t hist keep p)
    (wt : W v a) (live : Track (Born t hist) label) (old : Guard low keep label)
    (early : Early label j) (q : Bool) :
    HasView j (Originals low j p) v (paint low p q a) := by
  induction wt generalizing q with
  | ref =>
    cases label
    exact .ref ⟨(early p q).1,q,rfl⟩
  | @code n g m d s e ty safe env ih =>
    cases label with
    | code saved =>
      rw [at0,paintRead]
      refine .code ty (preserveSafe safe _ _ _) ?_ ?_
      · intro i y le bare
        have bound : y < j := (early p q).1 i y bare
        omega
      · intro i b eq
        have child : Early (saved i) j := fun r c => (early r c).2 i
        have u := ih i b eq (label:=saved i) (live i) (old i) child q
        rw [at0,paintRead] at u
        exact u
  | @gate d s u x good typed ih =>
    cases label with
    | gate g al sub =>
      have sc := (scope f live.1).2.2
      have eq := meet q al sc old.1 (col _ _ live.1)
      have child : Early sub j := reset (a:=sub) (q:=q ^^ p.gate g.birth)
        (p:=p) (R:=fun _ _ _ => True) (early p q)
      have w := ih (label:=sub) live.2 old.2 child (q ^^ p.gate g.birth)
      rw [at0,paintRead] at w ⊢
      rw [← show FirstPass.read (seen low p (q ^^ p.gate g.birth) s) 0 d =
            FirstPass.read (seen low p q u) 0 d from eq]
      exact .gate w

theorem agreeAt {s t j d} (e : Agree s t j d) {i} (used : UsesSlot d i) : s i = t i := by
  suffices f : ∀ d k s t j, Agree s t j d → UsesSlot.go i d k → s (i+k) = t (i+k) from f d 0 s t j e used
  intro a
  induction a with
  | var x => intro k s t j tEq u; simp only [UsesSlot.go] at u; subst x; exact tEq
  | arr _ _ ih jh =>
    intro k s t j eq h
    exact Or.elim h (ih k _ _ _ eq.1) (jh k _ _ _ eq.2)
  | all _ ih =>
    intro k s t j eq h
    exact ih (k+1) (add s (.ext j)) (add t (.ext j)) (j+1) eq h

theorem underlying (low p q a) : full (paint low p q a) = full a := by
  induction a generalizing q with
  | idx => rfl
  | ext => simp only [paint]; split <;> rfl
  | rx _ _ ih => exact ih _
  | arr _ _ ih jh => simp only [paint,full,ih,jh]
  | all _ ih => simp only [paint,full,ih]

theorem atomEq {a y low} (e : full a = .ext y) (le : low ≤ y) (p q) :
    paint low p q a = (if (q ^^ flips p a) then A.rx 0 (.ext y) else .ext y) := by
  induction a generalizing q with
  | ext => cases e; simp [paint,le,flips]
  | rx i a ih => rw [paint,flips,← Bool.xor_assoc]; exact ih e _
  | _ => cases e

def Coherent (s r : Env) (d : Ty) (low : Nat) (p : Ink) (q : Bool) :=
  ∀ i, UsesSlot d i → ∀ y, low ≤ y → full (s i) = .ext y →
     (flips p (s i) ^^ flips p (r i)) = q

theorem oldEq {s r d low p q j}
    (e : Agree (seen low p false s) (seen low p q r) j d) : Coherent s r d low p q := by
  intro i use y le src
  have eq := agreeAt e use
  simp only [seen] at eq
  have dst : full (r i) = .ext y := by
    rw [← underlying low p q,← eq,underlying,src]
  rw [atomEq src le,atomEq dst le] at eq
  revert eq
  generalize flips p (s i) = a
  generalize flips p (r i) = b
  cases q <;> cases a <;> cases b <;> simp

/-- The old-variable rule for retained names. The comparison is
    simultaneous for every free slot of the source type. -/
theorem suffix {low keep t d s r v i j n m past p} {seed : D v}
    (ps : Passes t d s r i j n m past seed) (col : Coloured t past keep p)
    (old : Guard low keep seed) : ∃ q, Coherent s r d low p q := by
  have start : HasView j (Originals low j p) v (at0 (seen low p false s) d) ∧
      Safe s ∧ Safe r ∧ Atomic s ∧ Atomic r := by
    cases ps with
    | head f live early ss st as' at' _ w _ _ _ _ _ _ =>
      have setupAt := setup f col w live old early false
      rw [at0,paintRead] at setupAt
      exact ⟨setupAt,ss,st,as',at'⟩
  obtain ⟨typed,ss,st,as',at'⟩ := start
  obtain ⟨y,⟨_,q,eq⟩,same⟩ := recover ps (Nat.le_refl _) (preserveSafe ss _ _ _)
    (preserveAtom as' _ _ _) (fun _ _ _ h => h.1) typed (sizeOf d + 1) (by omega)
  rw [at0,paintRead] at eq
  exact ⟨q,oldEq (same _ (preserveSafe st _ _ _) (preserveAtom at' _ _ _) eq)⟩

#print axioms recover
#print axioms setup
#print axioms suffix
end Cut17.Numbered.Shadow

````
