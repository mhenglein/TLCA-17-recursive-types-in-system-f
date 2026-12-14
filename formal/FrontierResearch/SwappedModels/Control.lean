import FrontierResearch.SwappedModels.Rectangle

/-! A fixed small type detects a distant leaf after the interchange.
The example is open in Y. It uses no retraction. -/
namespace F17.SwappedModels
open Pure.Model
open Tags (ap bot cb cp codes closedAp absD eval constFin closedAbs finAp Can)
open Tags.Boundary (finId)

open FiniteSpecialisation (a)

def U := Ty.all (.arr a (.var 1))
def test := Ty.arr U a
def witness := gate Joins.identity
def row := fill zero 0 witness

theorem rowClosed : valid row := fillValid vz _ (gateClosed Joins.ci)

def last (b : Bool) : Path → Bool
  | [] => b
  | j :: p => last j p
theorem lastFlip (b p) : last (!b) (flip p) = !(last b p) := by
  induction p generalizing b with
  | nil => rfl
  | cons j p h => exact h j

def profile (n : Nat) (b : Bool) : Tree :=
  fun p => if p.length = n ∧ last b p then total else Tags.tiny
def assign (n : Nat) (b : Bool) : Assign := front (profile n b) init

theorem profileStep (n b j) : view [j] (assign (n+1) b) = assign n j := by
  funext i p
  cases i with
  | zero => simp [view,sub,assign,profile,last,head]
  | succ i => rfl

theorem passed (t e n b) : pass n (ladder t e n b) U (assign n b) row := by
  induction n generalizing b with
  | zero =>
    apply isolated
    intro x q cx w y cy h
    rcases w with s|⟨s,rfl⟩
    · rw [witness,gateOff _ cx s,feedBot]
      exact Can.base _
    rw [witness,gateOn _ cx s,feed,feed,Joins.identity,eval finId (cy 0)]
    have v := root h
    cases b <;> exact v
  | succ n ih =>
    apply together
    · rw [show row (n+1) = bot by simp [row,fill,zero]]
      exact Can.base _
    intro j
    rw [profileStep]
    exact ih j

def inspect (x : Row) := ap (ap (x 0) (codes.get 1)) (codes.get 1)
def readAt (n : Nat) := bind (n+1) inspect
theorem inspectFin : continuous inspect :=
  fun h => finAp (finAp (h _) (constFin _)) (constFin _)
theorem readClosed (n) : Closed (readAt n) :=
  bindClosed inspectFin (fun _ h => closedAp (closedAp (h _) _) _) _
theorem reads (n) {x} (v : valid x) : feed (n+1) (readAt n) x = inspect x := by
  rw [readAt,evalBind inspectFin v]; simp [inspect,clip]
theorem nonzero : codes.get 1 ≠ bot := fun h =>
  (show bot (Tags.token 0) from h ▸ (show codes.get 1 (Tags.token 0) from Ent.refl))
theorem shows : inspect row = codes.get 1 := by
  change ap (ap witness (codes.get 1)) (codes.get 1) = _
  rw [witness,gate,eval (gateFin _) (codes.valid 1)]
  have eq : guard Joins.identity (codes.get 1) = Joins.identity :=
    funext fun _ => propext ⟨fun h => h.2,fun h => ⟨Ent.refl,h⟩⟩
  rw [eq,Joins.identity,eval finId (codes.valid _)]

theorem failed (t e n b) :
    ¬ top (n+1) (ladder t e (n+1) b) test (assign (n+1) b) (readAt (n+1)) := by
  intro h
  have v := h _ rowClosed (passed _ _ _ _)
  rw [reads _ rowClosed,shows] at v
  exact nonzero v


theorem reached (t e n b p) (l : List.length p = n) :
    sub p (ladder t e n b) = leaf (last b p) := by
  induction p generalizing n b with
  | nil => subst n; rfl
  | cons j p h =>
    cases n with
    | zero => simp at l
    | succ n => exact h n j (by simpa using l)

theorem finalTrue (n : Nat) (b : Bool) :
    ∃ p : Path, p.length = n+1 ∧ last b p = true := by
  induction n generalizing b with
  | zero => exact ⟨[true],rfl,rfl⟩
  | succ n h =>
    obtain ⟨p,l,r⟩ := h b
    exact ⟨b::p,by simp [l],r⟩

theorem forced {n t e b x}
    (h : pass (n+1) (ladder t e (n+1) b) U (exchange (assign (n+1) (!b))) x) :
    inspect x = bot := by
  obtain ⟨p,l,r⟩ := finalTrue n b
  have k := root (lower h (Nat.le_of_eq l))
  rw [reached _ _ _ _ _ l,r,l,Nat.sub_self] at k
  have u : pass 0 (leaf true) a (front (leaf true []) (view p (exchange (assign (n+1) (!b))))) (lit 0) := by
    intro q m
    have eq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst q; trivial
  have answer := k _ _ (litValid 0) (yes _ _) _ (litValid 0) u
  change (profile (n+1) (!b) (flip (p++[]))).holds (inspect x) at answer
  rw [List.append_nil,profile,if_neg (by simp [lastFlip,r])] at answer
  exact answer

theorem control (t e n b) :
    Closed (readAt (n+1)) ∧
    hit t e (n+1) b test (exchange (assign (n+1) (!b))) (readAt (n+1)) := by
  refine ⟨readClosed _,?_,?_⟩
  · intro x v h
    rw [reads _ v,forced (n := n) (t := t) (e := e) (b := b) h]
    exact Can.base _
  rw [reversible]
  exact failed _ _ _ _


def small := Ty.all test

theorem simpleControl (t e m) :
    route t e (m+1) small (fun _ => False) := by
  let n := m+1
  apply route.bind (n := n+1) (x := zero) vz
  apply route.stop
  let A := extend zero (n+1) (fun _ => False)
  let σ := exchange (assign (n+1) false)
  have q : quiet σ A := by
    rintro (_|i) k
    · exact (k (show A 0 from fun _ _ => rfl)).elim
    exact fun _ _ => rfl
  obtain ⟨p,l,r⟩ := finalTrue n true
  have bad : ¬ atPath t e (n+1) true U σ row p := by
    unfold atPath
    rw [reached _ _ _ _ _ l,r,l,Nat.sub_self]
    intro h
    have u : pass 0 (leaf true) a (front (leaf true []) (view p σ)) (lit 0) := by
      intro j v
      have eq : j = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst j; trivial
    have z := h _ _ (litValid 0) (yes _ _) _ (litValid 0) u
    change (profile (n+1) (!true) (flip (p++[]))).holds (inspect row) at z
    rw [List.append_nil,profile,if_neg (by rw [lastFlip true p,r]; simp),shows] at z
    exact nonzero z
  apply corner q (Nat.succ_pos _) rowClosed _ (Nat.le_of_eq l) (by omega) bad
  unfold σ
  rw [reversible]
  exact passed _ _ _ _

theorem limited (e d) : ¬ Embeds 0 (FiniteSpecialisation.Relative.T small) small e d := by
  intro h
  apply CarrierAmplification.necessary h
  simp [small,test,U,CarrierAmplification.check,Diagonal.safe,Instances.sign,a]

end F17.SwappedModels
