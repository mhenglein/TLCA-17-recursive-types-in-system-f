import FrontierResearch.BooleanPairing.Empty
import FrontierResearch.Positions.Mask

namespace F17.BooleanPairing.Orbit
open Pure.Model F17.Stream Positions
open Tags (ap cb bot val closedVal)

def inputs (x y : D) := push y (push x Raw.empty)
def join (p : Tm) (x y : D) := val p Raw.empty (inputs x y)

theorem valid {x y} (a : Closed x) (b : Closed y) : Valid (inputs x y) :=
  (Raw.valid.pushD a).pushD b

theorem good (p) {x y} (a : Closed x) (b : Closed y) : Closed (join p x y) :=
  closedVal _ Raw.valid (valid a b)

variable {t : Ty} {p l r : Tm}

theorem exactPair (h : Pair 0 t p l r) {x y} (a : Closed x) (b : Closed y) :
    ap (Raw.value l) (join p x y) = x ∧ ap (Raw.value r) (join p x y) = y := by
  have u := Tags.sound h.fst Raw.valid (valid a b)
  have v := Tags.sound h.snd Raw.valid (valid a b)
  simp only [inputs,val,Raw.ignore h.left,Raw.ignore h.right] at u v
  exact ⟨u,v⟩

theorem related (h : Pair 0 t p l r) (e : Prop) {x y u v}
    (a : Closed x) (b : Closed y) (c : Closed u) (d : Closed v) :
    holds e t σ (join p x y) (join p u v) ↔ holds e t σ x u ∧ holds e t σ y v := by
  constructor
  · intro q
    have i := program h.left e _ _ (good p a b) (good p c d) q
    have j := program h.right e _ _ (good p a b) (good p c d) q
    rw [(exactPair h a b).1,(exactPair h c d).1] at i
    rw [(exactPair h a b).2,(exactPair h c d).2] at j
    exact ⟨i,j⟩
  · intro q
    apply Positions.typing h.pair Raw.valid Raw.valid (valid a b) (valid c d)
      (fun _ => (two e).defaultTag _)
    intro i w k
    match i with
    | 0 => simp at k; subst w; exact q.2
    | 1 => simp at k; subst w; exact q.1
    | j+2 => simp at k

/-- Equal depth matters. Pairing bottom twice need not return bottom. -/
def block (p : Tm) (z : D) : Nat → Nat → D
  | 0, _ => bot
  | k+1, 0 => join p z (block p z k k)
  | k+1, i+1 => join p bot (block p z k i)

theorem closedBlock (p) {z} (a : Closed z) (n i) : Closed (block p z n i) := by
  induction n generalizing i with
  | zero => exact cb
  | succ k ih => cases i with
    | zero => exact good _ a (ih k)
    | succ i => exact good _ cb (ih i)

theorem blockTest (h : Pair 0 t p l r) {z} (a : Closed z) (e : Prop)
    (n i j) : holds e t σ (block p z n i) (block p z n j) ↔
      ∀ k, k < n → holds e t σ (if i = k then z else bot) (if j = k then z else bot) := by
  induction n generalizing i j with
  | zero => exact ⟨fun _ _ v => by omega,fun _ => basic _ _ _⟩
  | succ n ih =>
    have step (i) : block p z (n+1) i =
        join p (if i = 0 then z else bot) (block p z n (if i = 0 then n else i-1)) := by
      cases i <;> rfl
    have c (i : Nat) : Closed (if i = 0 then z else bot) := by split; exact a; exact cb
    rw [step i,step j,related h e (c i) (closedBlock p a _ _) (c j) (closedBlock p a _ _),ih]
    have eq (i k : Nat) (lt : k < n) : ((if i = 0 then n else i-1) = k) = (i = k+1) := by
      apply propext; split <;> omega
    constructor
    · rintro ⟨u,v⟩ k lt
      cases k with
      | zero => exact u
      | succ k =>
        have b := v k (by omega)
        simp only [eq i k (by omega),eq j k (by omega)] at b
        exact b
    · intro f
      refine ⟨f 0 (by omega),?_⟩
      intro k lt
      simp only [eq i k lt,eq j k lt]
      exact f (k+1) (by omega)


/-- A finite extra test on top of a baseline cannot detect a new bit. -/
theorem noFiniteChange (h : Pair 0 t p l r) {z} (a : Closed z)
    (q : holds False t σ bot z) (w : holds False t σ z bot)
    (u : holds False t σ z z) (v : R t z z) (d : ¬ R t bot z)
    {S : Fibre.Rel} (f : Fibre.Few S)
    (test : ∀ x y, Closed x → Closed y → holds False t σ x y → (R t x y ↔ S x y)) :
    False := by
  obtain ⟨rows,mem⟩ := f
  let n := rows.length + 1
  let b := block p z n
  have cv (i) : Closed (b i) := closedBlock p a n i
  have eq (i j) : S (b i) (b j) ↔
      ∀ k, k < n → R t (if i = k then z else bot) (if j = k then z else bot) := by
    apply Iff.trans (test _ _ (cv i) (cv j) ?_).symm (blockTest h a True n i j)
    apply (blockTest h a False n i j).mpr
    intro k _
    split <;> split <;> first | exact q | exact w | exact u | exact basic _ _ _
  have distinct (i j) (hj : j < n) (ne : i ≠ j) : S (b i) ≠ S (b j) := by
    intro e
    have ok : S (b i) (b j) := by
      rw [e,eq]
      intro k _
      split <;> first | exact v | exact basic _ _ _
    have bad := (eq i j).mp ok j hj
    simp [ne] at bad
    exact d bad
  let xs := (List.range n).map (fun i => S (b i))
  have nd : xs.Nodup := by
    unfold xs List.Nodup
    rw [List.pairwise_map]
    exact List.nodup_range.imp_of_mem (fun _ hj ne => distinct _ _ (List.mem_range.mp hj) ne)
  have le := nd.length_le_of_subset (l₂ := rows) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact mem _)
  simp [xs,n] at le
  omega

theorem noBody {b} (g : Fibre.Body b) (e : Returning.endsAt 0 b = true)
    (h : Pair 0 (.all b) p l r) : False := by
  have k : R (.all b) (mask big) (mask big) :=
    combine g (safe e _ _) (by rw [back]; exact high g)
  have d : ¬ R (.all b) bot (mask big) := by
    intro m
    have j := readPair m
    rw [back,show read bot = bot from Tags.apBot _] at j
    have x := empty g bigClosed j
    exact (show bot .ground from x ▸ (show big .ground from trivial))
  have mb : mask bot = bot := by
    apply detect (closedMask cb)
    exact back bot
  apply noFiniteChange h (closedMask bigClosed) (by simpa [mb] using safe e bot big)
    (by simpa [mb] using safe e big bot) (safe e _ _) k d
    (S := fun x y => R b (read x) (read y))
  · obtain ⟨ls,m⟩ := few g
    exact ⟨ls.map (fun pred y => pred (read y)),fun x =>
      List.mem_map.mpr ⟨_,m (read x),rfl⟩⟩
  · exact fun _ _ _ _ base => ⟨readPair,combine g base⟩

end F17.BooleanPairing.Orbit
