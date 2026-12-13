/- The family ∀Y.Y→(Y→Y)→(Y→B)→B, with one position omitted.
   D is the domain of closed semantic values. T indexes common tags.
   Tests are written on raw sequences. We require steady inputs at every
   arrow, so only the restrictions to eventually constant sequences matter. -/
namespace F17.UnsafeGuard.Endo

abbrev Vec (D : Type) := Nat → D
abbrev Test (D : Type) := Vec D → Prop
abbrev Policy (T D : Type) := T → Test D → Prop

variable {D T : Type}
def diag (x : D) : Vec D := fun _ => x
def skip (n j : Nat) := if j < n then j else j + 1
def dropAt (n : Nat) (u : Vec D) : Vec D := fun j => u (skip n j)
def liftAt (n : Nat) (q : Test D) : Test D := fun u => q (dropAt n u)
def insertAt (n : Nat) (u : Vec D) : Vec D :=
  fun j => if j < n then u j else u (j-1)

theorem sectionAt (n : Nat) (u : Vec D) : dropAt n (insertAt n u) = u := by
  funext j
  by_cases lt : j < n
  · simp [dropAt,skip,insertAt,lt]
  · simp [dropAt,skip,insertAt,lt,show ¬j+1 < n by omega]

def steady (u : Vec D) := ∃ k, ∀ j, k ≤ j → u (j+1) = u j

theorem dropSteady {u : Vec D} (h : steady u) (n : Nat) : steady (dropAt n u) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+n,fun j hj => ?_⟩
  simp [dropAt,skip,show ¬j < n by omega,show ¬j+1 < n by omega,hk (j+1) (by omega)]

theorem insertSteady {u : Vec D} (h : steady u) (n : Nat) : steady (insertAt n u) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+n+1,fun j hj => ?_⟩
  have a := hk (j-1) (by omega)
  rw [show j-1+1 = j by omega] at a
  simp only [insertAt,if_neg (show ¬j < n by omega),if_neg (show ¬j+1 < n by omega),
    Nat.add_sub_cancel]
  exact a

theorem fixed {u : Vec D} (h : steady u) : ∃ k, ∀ n, k ≤ n → dropAt n u = u := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun n hn => funext fun j => ?_⟩
  unfold dropAt skip
  split
  · rfl
  · exact hk j (by omega)

def mixed (x y : D) (q : Test D) := ∃ u, steady u ∧ q u ∧ ∃ i j, u i = x ∧ u j = y

/-- A restriction on constant tuples covers the bottom, spare and carrier
conditions. Only the distinguished tag needs a further mixed witness. -/
def large (requirements : T → (D → Prop) → Prop) : Policy T D :=
  fun t q => requirements t (fun x => q (diag x))
def small (requirements : T → (D → Prop) → Prop) (s : T) (x y : D) : Policy T D :=
  fun t q => large requirements t q ∧ (t = s → mixed x y q)
def lifts (W V : Policy T D) :=
  ∀ t q, W t q → ∀ n, V t (liftAt n q)

theorem policyLifts {req : T → (D → Prop) → Prop} {s : T} {x y : D}
    (spare : ∀ p, req s p → p x) : lifts (large req) (small req s x y) := by
  intro t q h n
  refine ⟨h,?_⟩
  rintro rfl
  let u := fun j : Nat => if j = n then y else x
  have eq : dropAt n u = diag x := by
    funext j
    have ne : skip n j ≠ n := by unfold skip; split <;> omega
    simp [dropAt,u,ne,diag]
  refine ⟨u,⟨n+1,fun j hj => ?_⟩,?_,n+1,n,by simp [u],by simp [u]⟩
  · simp [u,show j ≠ n by omega,show j+1 ≠ n by omega]
  rw [liftAt,eq]
  exact spare _ h

variable (ap : D → D → D) (code : T → D)
def act (f x : Vec D) : Vec D := fun i => ap (f i) (x i)
theorem actSteady {f u : Vec D} (a : steady f) (b : steady u) : steady (act ap f u) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,g⟩ := b
  refine ⟨k+l,fun j hj => ?_⟩
  simp only [act,h j (by omega),g j (by omega)]

def arr (q b : Test D) : Test D := fun f => ∀ u, steady u → q u → b (act ap f u)

theorem liftArrow (n : Nat) (q b : Test D) :
    arr ap (liftAt n q) (liftAt n b) = liftAt n (arr ap q b) := by
  funext f
  apply propext
  constructor
  · intro h u st hu
    have t : liftAt n q (insertAt n u) := by rwa [liftAt,sectionAt]
    have v : b (act ap (dropAt n f) (dropAt n (insertAt n u))) := h _ (insertSteady st n) t
    rwa [sectionAt] at v
  · intro h u st hu
    exact h (dropAt n u) (dropSteady st n) hu

def body (q b : Test D) :=
  arr ap q (arr ap (arr ap q q) (arr ap (arr ap q b) b))
def family (W : Policy T D) (b : Test D) : Test D :=
  fun d => ∀ t q, W t q → body ap q b (act ap d (diag (code t)))
def input (W : Policy T D) (b : Test D) := arr ap (family ap code W b) b

variable {W V : Policy T D}
theorem project (p : lifts W V) {b : Test D} {n : Nat} {d : Vec D}
    (ok : family ap code V (liftAt n b) d) : family ap code W b (dropAt n d) := by
  intro t q h
  have rel := ok t _ (p t q h n)
  unfold body at *
  simp only [liftArrow] at rel
  exact rel

theorem transfer (p : lifts W V) {b : Test D} {f : Vec D}
    (ok : input ap code W b f) (n : Nat) (fix : dropAt n f = f) :
    input ap code V (liftAt n b) f := by
  intro d st hd
  change b (act ap (dropAt n f) (dropAt n d))
  rw [fix]
  exact ok _ (dropSteady st n) (project ap code p hd)

theorem readerReply (p : lifts W V) {b : Test D} {f : Vec D}
    (st : steady f) (ok : input ap code W b f) {reply : Vec D}
    (sr : steady reply)
    (test : ∀ n, input ap code V (liftAt n b) f → liftAt n b reply) : b reply := by
  obtain ⟨k,h⟩ := fixed st
  obtain ⟨l,g⟩ := fixed sr
  have step := test (k+l) (transfer ap code p ok _ (h _ (by omega)))
  rwa [liftAt,g (k+l) (by omega)] at step

def reader (W : Policy T D) (z : Test D) : Test D :=
  fun j => ∀ a p, W a p → ∀ x, steady x → p x →
    ∀ t b, W t b → ∀ f, steady f → input ap code W b f →
    ∀ u, steady u → z u →
    b (act ap (act ap (act ap (act ap (act ap j (diag (code a))) x) (diag (code t))) f) u)

theorem readerTransfer (p : lifts W V) {z : Test D} {j : Vec D}
    (sj : steady j) (ok : reader ap code V z j) : reader ap code W z j := by
  intro a q w x sx qx t b wb f sf hf u su zu
  obtain ⟨k,h⟩ := fixed sx
  have xk : liftAt k q x := by rwa [liftAt,h k (Nat.le_refl k)]
  refine readerReply ap code p sf hf ?_ (fun n hn =>
    ok a _ (p a q w k) x sx xk t _ (p t b wb n) f sf hn u su zu)
  have sc (t : T) : steady (diag (code t)) := ⟨0,fun _ _ => rfl⟩
  exact actSteady ap (actSteady ap (actSteady ap (actSteady ap
    (actSteady ap sj (sc a)) sx) (sc t)) sf) su

def delta (C : D → Prop) : Test D := fun u => ∃ x, C x ∧ u = diag x

theorem silent {C : D → Prop} {x y : D} (ne : x ≠ y) {q : Test D}
    (hx : q (diag x)) (hy : q (diag y)) (mix : mixed x y q)
    {k : Vec D} (good : arr ap q (delta C) k)
    (i : Nat) (fx : ap (k i) x = x) (fy : ap (k i) y = y) : False := by
  obtain ⟨u,st,h,j,l,a,b⟩ := mix
  obtain ⟨_,_,ax⟩ := good _ ⟨0,fun _ _ => rfl⟩ hx
  obtain ⟨_,_,ay⟩ := good _ ⟨0,fun _ _ => rfl⟩ hy
  obtain ⟨_,_,au⟩ := good _ st h
  have same {v : Vec D} {d : D} (e : act ap k v = diag d) (r s : Nat) :
      ap (k r) (v r) = ap (k s) (v s) :=
    (congrFun e r).trans (congrFun e s).symm
  apply ne
  have m := same au j l
  rw [a,b] at m
  exact fx.symm.trans ((same ax i j).trans (m.trans ((same ay l i).trans fy)))

end F17.UnsafeGuard.Endo
