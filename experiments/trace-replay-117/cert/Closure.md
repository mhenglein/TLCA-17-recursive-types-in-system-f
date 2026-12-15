# cert/Closure.lean · conditional review input

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Traversal
open F17 FirstPass
namespace Cut17.Saved

/-- A predicate on pairs of actual slot values that constrains only the
    slots free in the written type. Bound pairs are equal until opened. -/
-- Prefer a certificate over pattern matching on the two operands:
-- both may be reception tokens and only the outer token matters.
inductive Linked (p : Nat → Bool) (q : Bool) (n : Nat) : A → A → Prop where
  | eq {x} : Linked p q n x x
  | left {x i} : i < n → p i = q → Linked p q n (.rx i x) x
  | right {x i} : i < n → p i = q → Linked p q n x (.rx i x)

def Slots (p : Nat → Bool) (q : Bool) (n : Nat) : Ty → Env → Env → Prop
  | .var i,s,t => Linked p q n (s i) (t i)
  | .arr a b,s,t => Slots p q n a s t ∧ Slots p q n b s t
  | .all b,s,t => ∀ x, Slots p q n b (add s x) (add t x)

inductive Clean (p : Nat → Bool) (n : Nat) : V → Prop where
  | ref {i a} : Clean p n (.ref i a)
  | code {m s e} : (∀ i, Clean p n (e i)) → Clean p n (.code m s e)
  | gate {d s t v q} : Slots p q n d s t → Clean p n v → Clean p n (.gate d s t v)

def Stack (p : Nat → Bool) (n : Nat) (l : Fs) :=
  ∀ x, F.arg x ∈ l → Clean p n x

theorem reversed {p q n d s t} (a : Slots p q n d s t) : Slots p q n d t s := by
  induction d generalizing s t with
  | var i =>
    simp only [Slots] at *
    generalize s i = a0, t i = b0 at *
    cases a with
    | eq => exact .eq
    | left l h => exact .right l h
    | right l h => exact .left l h
  | arr _ _ ih jh => exact ⟨ih a.1,jh a.2⟩
  | all _ ih => exact fun x => ih (a x)

def Ext (n : Nat) (p r : Nat → Bool) := ∀ i < n, r i = p i

theorem slotsExt {p q n d s t r j} (h : Slots p q n d s t) (l : n ≤ j) (e : Ext n p r) :
    Slots r q j d s t := by
  induction d generalizing s t with
  | var i =>
    simp only [Slots] at *
    generalize s i = a0, t i = b0 at *
    cases h with
    | eq => exact .eq
    | left a b => exact .left (by omega) ((e _ a).trans b)
    | right a b => exact .right (by omega) ((e _ a).trans b)
  | arr _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | all _ ih => exact fun x => ih (h x)

theorem carry {p q n d s t u v}
    (h : Slots p q n d s t)
    (e : ∀ i, Linked p q n (s i) (t i) → Linked p q n (u i) (v i)) :
    Slots p q n d u v := by
  induction d generalizing s t u v with
  | var i => exact e i h
  | arr _ _ ih jh => exact ⟨ih h.1 e,jh h.2 e⟩
  | all _ ih =>
    intro x
    apply ih (h x)
    intro i
    cases i with
    | zero => exact fun _ => .eq
    | succ i => exact e i

theorem weaken {p n x r j} (h : Clean p n x) (l : n ≤ j) (e : Ext n p r) :
    Clean r j x := by
  induction h with
  | ref => exact .ref
  | code _ ih => exact .code ih
  | gate a _ ih => exact .gate (slotsExt a l e) ih

theorem across {d s t n l j u p q} (h : Jump d s t n l j u)
    (a : Slots p q n d s t) (g : Stack p n l) :
    ∃ r, n ≤ j ∧ Ext n p r ∧ Stack r j u := by
  induction h generalizing p with
  | done z =>
    refine ⟨p,by omega,fun _ _ => rfl,?_⟩
    intro x hx
    apply g x
    have turnMem : ∀ {a b l u}, Turn a b l u → F.arg x ∈ u → F.arg x ∈ l := by
      intro a b l u step mem
      cases step <;> simpa using mem
    exact turnMem z hx
  | arr _ ih =>
    obtain ⟨r,le,e,b⟩ := ih a.2 (fun x k => g x (List.mem_cons_of_mem _ k))
    refine ⟨r,le,e,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq | mem
    · cases eq
      exact weaken (.gate (reversed a.1) (g _ List.mem_cons_self)) le e
    · exact b _ mem
  | @all d s t n l j u x _ ih =>
    let z := fun i => if i = n then q else p i
    have old : Ext n p z := fun i hi => if_neg (by omega)
    have opened : Slots z q (n+1) d (add s (.rx n x)) (add t x) := by
      apply carry (slotsExt (a x) (Nat.le_succ n) old)
      intro i _
      cases i with
      | zero => exact .left (Nat.lt_succ_self _) (by simp [z])
      | succ i => assumption
    obtain ⟨r,le,e,b⟩ := ih opened (fun y k =>
      weaken (g y (List.mem_cons_of_mem _ k)) (Nat.le_succ n) old)
    exact ⟨r,by omega,fun i hi => (e i (by omega)).trans (old i hi),fun y hy => b y (by simpa using hy)⟩

theorem localStep {p n v l x u} (h : Local v l x u)
    (a : Clean p n v) (g : Stack p n l) : Clean p n x ∧ Stack p n u := by
  cases h with
  | fetch => cases a with | code e => exact ⟨e _,g⟩
  | app =>
    cases a with
    | code e =>
      refine ⟨.code e,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with eq|tl
      · cases eq; exact .code e
      · exact g _ tl
  | lam =>
    cases a with
    | code e =>
      refine ⟨.code ?_,fun y hy => g y (List.mem_cons_of_mem _ hy)⟩
      intro i
      cases i with
      | zero => exact g _ List.mem_cons_self
      | succ i => exact e i
  | inst => cases a with | code e => exact ⟨.code e,fun y hy => g y (by simpa using hy)⟩
  | gen => cases a with | code e => exact ⟨.code e,fun y hy => g y (List.mem_cons_of_mem _ hy)⟩

/-- Any two-colouring of old slots that is consistent on each written
    gate can be extended through an entire closure run. All previous
    colours survive, including those on slots in saved environments. -/
theorem noMerge {v l n j z f p} (h : Exec v l n j z f)
    (a : Clean p n v) (g : Stack p n l) :
    ∃ r, n ≤ j ∧ Ext n p r ∧ Clean r j z ∧ Stack r j f := by
  induction h generalizing p with
  | done => exact ⟨_,Nat.le_refl _,fun _ _ => rfl,a,g⟩
  | step _ h _ ih =>
    obtain ⟨b,c⟩ := localStep h a g
    exact ih b c
  | gate _ hop _ ih =>
    cases a with
    | gate slots sub =>
      obtain ⟨r,le,e,next⟩ := across hop slots g
      obtain ⟨w,ll,d,cv,cs⟩ := ih (weaken sub le e) next
      exact ⟨w,Nat.le_trans le ll,fun i hi => (d i (by omega)).trans (e i hi),cv,cs⟩

theorem start (u v : Ty) (e d : Tm) (p : Nat → Bool) : Clean p 0 (root u v e d) := by
  have allEq : ∀ a s, Slots p false 0 a s s := by
    intro a
    induction a with
    | var => exact fun _ => .eq
    | all _ ih => exact fun _ _ => ih _
    | arr _ _ ih jh => exact fun _ => ⟨ih _,jh _⟩
  unfold root applyV close
  refine .code ?_
  intro i
  cases i with
  | succ => exact .code (fun _ => .ref)
  | zero =>
    refine .gate (allEq _ _) (.code ?_)
    intro j
    cases j with
    | zero => exact .ref
    | succ => exact .code (fun _ => .ref)

theorem enters {p n s j d} : Stack p n (enter s j d) := by
  induction d generalizing s j with
  | var => intro x h; simp [enter] at h
  | all _ ih =>
    intro x h
    simp only [enter,List.mem_cons] at h
    rcases h with e|tl
    · cases e
    · exact ih _ tl
  | arr _ _ _ ih =>
    intro x h
    rcases List.mem_cons.mp h with e|tl
    · cases e; exact .ref
    · exact ih _ tl

theorem atHead {d s t v i j n p} (h : Recorded d s t v i j n)
    (a : Clean p n v) : ∃ q l r, Exec v (enter s j d) n q (.ref i (at0 t d)) l ∧
    n ≤ q ∧ Ext n p r ∧ Stack r q l := by
  cases h with
  | head _ _ _ _ _ _ run _ _ _ =>
    obtain ⟨r,le,ex,_,st⟩ := noMerge run a enters
    exact ⟨_,_,r,run,le,ex,st⟩
#print axioms atHead

#print axioms noMerge
#print axioms start
end Cut17.Saved

````
