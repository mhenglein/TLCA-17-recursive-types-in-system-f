# cert/Odd.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Ages
open F17 FirstPass
namespace Cut17.Numbered.Shadow

/-- The all-one test needs the actual occurrence of input 0.
    The unused default cells of a closed code environment also carry
    index 0, so the bound on accessible entries is essential. -/
def Real : V → Bool → Prop
  | .ref i _, q => i = 0 → q = true
  | .code m _ e, q => ∃ k, m.bound k ∧ ∀ i, i < k → Real (e i) q
  | .gate _ _ _ x, q => Real x (!q)

def Pile : Fs → Bool → Prop
  | [], _ => True
  | .arg x::l, q => Real x q ∧ Pile l q
  | .inst _::l, q => Pile l q
  | .up _::l, q | .down _::l, q => Pile l (!q)

theorem localReal {q v l x u} (mv : Local v l x u) (a : Real v q) (b : Pile l q) :
    Real x q ∧ Pile u q := by
  cases mv <;> obtain ⟨k,ok,env⟩ := a
  case fetch => exact ⟨env _ ok,b⟩
  case app => exact ⟨⟨k,ok.1,env⟩,⟨k,ok.2,env⟩,b⟩
  case lam =>
    refine ⟨⟨k+1,ok,?_⟩,b.2⟩
    rintro (_|i) lt
    · exact b.1
    · exact env _ (Nat.lt_of_succ_lt_succ lt)
  case inst => exact ⟨⟨k,ok,env⟩,b⟩
  case gen => exact ⟨⟨k,ok,env⟩,b⟩

theorem tipReal {a b i l u q} {z : Deck l} {e : Deck u}
    (step : Ending (_a:=a) (_b:=b) z e) (pair : a = .rx i b ∨ b = .rx i a)
    (old : Pile l q) : Pile u (!q) := by
  cases step with
  | keep => rcases pair with p|p <;> cases p
  | down | up => simp only [Pile,Bool.not_not]; exact old
  | cancel => exact old

def allOn : Ink := ⟨fun _ => true,fun _ => true⟩

theorem openReal {ev path d s t w pos n j l u m k q} {z : Deck l} {r : Deck u}
    (op : Opening ev path d s t w pos n j z r m k) (al : Aligned s t w)
    (sc : d.ok w.length) (h : Pile l q) : Pile u (!q) := by
  induction op with
  | @stop i s t w _ _ _ _ _ _ _ endAt =>
    have lt : i < w.length := sc
    have p := al i
    rw [List.getElem?_eq_getElem lt] at p
    exact tipReal endAt p h
  | arr _ _ ih =>
    refine ⟨?_,ih al sc.2 h.2⟩
    simp only [Real,Bool.not_not]; exact h.1
  | all _ ih => exact ih (extend al _ _) sc h

theorem active {v l n m past x f j k hist q}
    {a : D v} {b : Deck l} {c : D x} {e : Deck f}
    (r : Run n m past j k hist a b c e) (assigned : Since allOn past hist)
    (h : Real v q) (s : Pile l q) : Real x (q ^^ change allOn past hist) := by
  induction r generalizing q with
  | done => simp only [change,Bool.xor_self,Bool.xor_false]; exact h
  | step _ mv _ _ ih =>
    obtain ⟨a,b⟩ := localReal mv h s
    exact ih assigned a b
  | @gate d s₁ t x l n j u m h' k y z f hist past g ok a b c e r ready jump op sub ih =>
    let ev : Event := ⟨g,d,s₁,t,n,j,m,h'⟩
    obtain ⟨more,eq⟩ := (history sub).2.2
    have sc := (assigned more ev past eq (Nat.le_refl _)).1.1
    have rest : Since allOn (ev::past) hist :=
      fun a b c e lt => assigned a b c e (Nat.le_trans (Nat.le_succ _) lt)
    have next := ih rest (q:=!q) h (openReal op ok sc s)
    have same : ((!q) ^^ change allOn (ev::past) hist) = (q ^^ change allOn past hist) := by
      have e : total allOn (ev::past) = (true ^^ total allOn past) := rfl
      rw [change,change,e]
      cases q <;> cases total allOn past <;> cases total allOn hist <;> rfl
    rw [same] at next
    exact next

theorem sinceOn {t n m hist} (f : Forest t n m hist) (past) : Since allOn past hist := by
  intro front e back eq _
  have mem : e ∈ hist := by rw [eq]; simp
  suffices ∀ e ∈ hist, e.written.ok e.tag.slots.length from
    ⟨⟨this _ mem,fun _ _ => rfl⟩,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  clear eq mem
  induction f with
  | base => simp
  | add h used _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|m
    · exact (scope h used).2.2
    · exact ih _ m

theorem atRoot {u v : Ty} {e d : Tm} (he : Has 0 [] e (.arr u v))
    (hd : Has 0 [] d (.arr v u)) : Real (root u v e d) false := by
  have closed (m : Tm) (q) (h : m.bound 0) : Real (close m) q :=
    ⟨0,h,fun i lt => False.elim (Nat.not_lt_zero _ lt)⟩
  have apply {x y q} (f : Real x q) (a : Real y q) : Real (applyV x y) q := by
    refine ⟨2,⟨by show 1<2; decide,by show 0<2; decide⟩,?_⟩
    rintro (_|i) _
    · exact a
    · exact f
  exact apply (closed _ _ hd.bound) (apply (closed _ true he.bound) (fun _ => rfl))

theorem entryPile {s d j q} (pos : 0 < j) : Pile (enter s j d) q := by
  induction d generalizing s j with
  | var => trivial
  | arr _ _ _ ih => exact ⟨fun h => by omega,ih (by omega)⟩
  | all _ ih => exact ih (by omega)

/-- At the initial reference use accessibility of the closed code.
    Thereafter all earlier references matching the requested name have
    the prescribed side. -/
def Opposite {v} (seed : D v) (i j : Nat) (q : Bool) :=
  (i = 0 ∧ q = false ∧ Real v q) ∨ Side allOn (Old j) (Earlier j (Expect i (!q))) seed q

theorem oddPass {v s t d i j n m past l occ k h hist q} {seed : D v} {deck : Deck l}
    (ss : Safe s) (st : Safe t) (wt : W v (at0 s d)) (lt : i < j)
    (r : Run (z:=.ref i (at0 t d)) n m past k h hist seed (entry s j d) (.ref occ) deck)
    (ft : Fit (at0 t d) l) (sh : Shape d j (drop l))
    (paint : Since allOn past hist) (side : Opposite seed i j q) (early : Early seed j) :
    (∃ a, Transfers allOn true d j t l a) ∧
    ∀ {u b g w x} {label : D x}, Pick (showEnv t) d (drop l) u b g w →
      Selected deck u label → Opposite label (j+u) (j+width d) (!q) := by
  have parity : change allOn past hist = true := by
    rcases side with ⟨rfl,rfl,live⟩|ex
    · have hit := active r paint live (entryPile (by omega))
      have e := hit rfl
      simpa using e
    · have eq := (onePass ss st wt lt r ft sh paint ex).1 rfl
      revert eq
      generalize change allOn past hist = y
      cases q <;> cases y <;> decide
  obtain ⟨_,⟨a,walk,_⟩,sub⟩ := onePass ss st wt lt r ft sh paint (early _ q)
  rw [parity] at walk sub
  refine ⟨⟨_,walk⟩,?_⟩
  intro u b g w x label pick sel
  right
  simpa using sub pick sel

/- A fixed run and deck at every node together with the older rule
    for every earlier pass boundary and the direct whole-prefix rule.
    The transfers on each pass are odd when every choice counts. -/
mutual
inductive Both (t : Ty) : Starts → Ty → Env → Env → {v : V} → Nat → Nat → Nat →
    Nat → List Event → D v → Prop where
  | head {starts d s a v i j n m past l occ k h hist} {seed : D v} {deck : Deck l} :
      OlderRule t d s a past starts →
      Forest t n m past → Track (Born t past) seed → Early seed j →
      Safe s → Safe a → Atomic s → Atomic a → i < j →
      W v (at0 s d) →
      Run (z:=.ref i (at0 a d)) n m past k h hist seed (entry s j d) (.ref occ) deck →
      Fit (at0 a d) l → Shape d j (drop l) → Forest t k h hist →
      DataAt t d s a i j n m past seed hist deck occ →
      (∃ z, Transfers allOn true d j a l z) →
      (∀ u b g w, Pick (showEnv a) d (drop l) u b g w →
        Branch t ((j,n)::starts) b (through a l u) (through s (enter s j d) u) (j+u) (j+width d) k h hist deck u) →
      Both t starts d s a i j n m past seed

inductive Branch (t : Ty) : Starts → Ty → Env → Env → Nat → Nat → Nat → Nat → List Event →
    {l : Fs} → Deck l → Nat → Prop where
  | atSlot {starts d s a i j k h hist l u x} {deck : Deck l} {label : D x} :
      Selected deck u label → Both t starts d s a i j k h hist label →
      Branch t starts d s a i j k h hist deck u
end


theorem paired {t d s r v i j n m past starts} {seed : D v}
    (ps : Passes t d s r i j n m past seed) (cov : Covers v j n starts)
    (q : Bool) (opp : Opposite seed i j q)
    (fuel : Nat) (size : sizeOf d < fuel) : Both t starts d s r i j n m past seed := by
  induction fuel generalizing d s r v i j n m past starts q with
  | zero => omega
  | succ fuel ih =>
    have old := earlier ps cov
    cases ps with
    | head f live early ss st aa ab lt w run ft sh f' data kids =>
      obtain ⟨parity,sub⟩ := oddPass ss st w lt run ft sh (sinceOn f' _) opp early
      refine .head old f live early ss st aa ab lt w run ft sh f' data parity ?_
      intro k u g x pick
      have small := Tied.smaller pick
      cases kids k u g x pick with
      | atSlot sel child =>
        exact .atSlot sel (ih child (coverChild cov run.forget sel) (!q) (sub pick sel) (by omega))

theorem fromEquation {u v : Ty} {e d : Tm} (o : v.ok 0) (he : Has 0 [] e (.arr u v))
    (hd : Has 0 [] d (.arr v u)) (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    Both v [] u base base 0 1 0 1 [] (start u v e d) :=
  paired (allPasses o he hd raw) (coversRoot u v e d) false
    (.inl ⟨rfl,rfl,atRoot he hd⟩) (sizeOf u+1) (Nat.lt_succ_self _)

#print axioms oddPass
#print axioms fromEquation
end Cut17.Numbered.Shadow

````
