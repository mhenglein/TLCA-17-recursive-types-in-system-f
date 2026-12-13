import FrontierResearch.Model
import FrontierResearch.Erase
import FrontierResearch.Split

namespace F17.Paths
open Pure.Model Tm

structure Pair (n : Nat) (t : Ty) (p l r : Tm) : Prop where
  node : Has n [t,t] p t
  test : ∀ b : Bool, Has n [] (if b then r else l) (.arr t t)
  law : ∀ b : Bool, Conv (app (if b then r else l) p) (var (if b then 0 else 1))

abbrev Point := { X : D // Closed X }
def nil : Point := ⟨fun _ => False, fun _ _ _ h => h⟩
def top : Point := ⟨fun _ => True, fun _ _ _ _ => trivial⟩
def yes (a : Tok) : Point := ⟨fun b => Ent a b, fun _ _ e h => h.trans e⟩
def no (a : Tok) : Point := ⟨fun b => ¬ Ent b a, fun _ _ e h g => h (e.trans g)⟩
def base : Env := fun _ => nil.val
theorem valid : Valid base := fun _ => nil.property

def join (p : Tm) (x : Bool → Point) : Point :=
  ⟨sem (erase p) (push (x true).val (push (x false).val base)),
    closed _ ((valid.pushD (x false).property).pushD (x true).property)⟩

theorem up {p : Tm} {x y : Bool → Point}
    (h : ∀ b a, (x b).val a → (y b).val a) (a) :
    (join p x).val a → (join p y).val a := by
  unfold join
  apply mono
  intro i
  match i with
  | 0 => exact h true
  | 1 => exact h false
  | _+2 => exact fun _ e => e

theorem fixed {m : Tm} {k} (h : m.bound k) : m.liftAt k = m := by
  induction m generalizing k with
  | var i => exact congrArg var (if_pos h)
  | app f x u v => rw [liftAt,u h.1,v h.2]
  | lam t x u => rw [liftAt,u h]
  | inst f t u => rw [liftAt,u h]
  | gen f u => rw [liftAt,u h]

variable {n : Nat} {t : Ty} {p l r : Tm}

theorem read (q : Pair n t p l r) (b : Bool) (a : Tok) (x : Bool → Point) :
    (x b).val a ↔ ∃ us, sem (erase (if b then r else l)) base (.arr us a) ∧
      Fits (join p x).val us := by
  have e := sound (erase_conv (q.law b))
    ((valid.pushD (x false).property).pushD (x true).property)
  have s := congrArg erase (fixed (q.test b).bound)
  rw [erase_lift,List.length_nil] at s
  have z (X : D) (ρ : Env) := shift0 (erase (if b then r else l)) X ρ
  unfold Pure.shift at z
  rw [s] at z
  simp only [erase,sem,z] at e
  apply Iff.symm
  cases b <;> exact Iff.of_eq (congrFun e a)

theorem privateToken (q : Pair n t p l r) (b : Bool) (a : Tok) :
    ∃ u, ∀ x, (join p x).val u ↔ (x b).val a := by
  classical
  let lo := fun i => if i = b then yes a else nil
  let hi := fun i => if i = b then no a else top
  obtain ⟨us,h,f⟩ := (read q b a lo).mp (by simp [lo,yes,Ent.refl])
  have bad : ¬ Fits (join p hi).val us := by
    intro g
    have e := (read q b a hi).mpr ⟨us,h,g⟩
    simp [hi,no,Ent.refl] at e
  unfold Fits at bad
  have bad := Classical.not_forall.mp bad
  obtain ⟨u,d⟩ := bad
  have m := Classical.byContradiction fun nm => d fun hm => False.elim (nm hm)
  have d := fun v => d fun _ => v
  refine ⟨u, fun x => ⟨fun h' => ?_, fun v => ?_⟩⟩
  · apply Classical.byContradiction
    intro v
    apply d
    refine up (x := x) ?_ u h'
    intro i c w
    by_cases e : i = b
    · subst i
      simp only [hi,if_true,no]
      exact fun g => v ((x b).property g w)
    · simp [hi,e,top]
  · refine up (x := lo) ?_ u (f u m)
    intro i c w
    by_cases e : i = b
    · subst i
      simp only [lo,if_true,yes] at w
      exact (x b).property w v
    · simp [lo,e,nil] at w

def Word : Nat → Type
  | 0 => Unit
  | k+1 => Bool × Word k

def tree (p : Tm) : (k : Nat) → (Word k → Point) → Point
  | 0, x => x ()
  | k+1, x => join p fun b => tree p k fun w => x (b,w)

noncomputable def tag (q : Pair n t p l r) (b : Bool) (a : Tok) :=
  Classical.choose (privateToken q b a)

noncomputable def path (q : Pair n t p l r) : (k : Nat) → Word k → Tok → Tok
  | 0, _, a => a
  | k+1, (b,w), a => tag q b (path q k w a)

theorem exactPath (q : Pair n t p l r) (k) (w : Word k) (a) (x : Word k → Point) :
    (tree p k x).val (path q k w a) ↔ (x w).val a := by
  induction k with
  | zero => cases w; exact Iff.rfl
  | succ k ih =>
    obtain ⟨b,w⟩ := w
    rw [tree,path]
    exact (Classical.choose_spec (privateToken q b _) _).trans (ih w _)

theorem reflect (q : Pair n t p l r) (k) (w v : Word k) (a c)
    (e : Ent (path q k w a) (path q k v c)) : w = v ∧ Ent a c := by
  classical
  let x := fun i => if i = w then yes a else nil
  have h := (exactPath q k v c x).mp ((tree p k x).property e
    ((exactPath q k w a x).mpr (by simp [x,yes,Ent.refl])))
  by_cases d : v = w
  · subst v
    exact ⟨rfl,by simpa [x,yes] using h⟩
  · simp [x,d,nil] at h

theorem tables (q : Pair n t p l r) (k) :
    Function.Injective (fun f : Word k → Bool =>
      tree p k fun w => if f w then top else nil) := by
  intro f g h
  funext w
  have d := congrArg (fun u : Point => u.val (path q k w .ground)) h
  dsimp only at d
  rw [propext (exactPath q k w .ground _),propext (exactPath q k w .ground _)] at d
  cases a : f w <;> cases b : g w <;> simp [a,b,top,nil] at d ⊢

end F17.Paths

namespace F17.Paths
open Pure.Model Tm
variable {n : Nat} {t : Ty} {p l r : Tm}

def raw (t : Ty) (p : Tm) : (k : Nat) → (Word k → Bool) → Tm
  | 0, f => var (if f () then 1 else 0)
  | k+1, f => app (app (lam t (lam t p)) (raw t p k fun w => f (false,w)))
    (raw t p k fun w => f (true,w))

theorem typed (q : Pair n t p l r) (ok : t.ok n) (k) (f : Word k → Bool) :
    Has n [t,t] (raw t p k f) t := by
  induction k with
  | zero => rw [raw]; split <;> exact .var rfl
  | succ k ih =>
    have h : Has n [] (lam t (lam t p)) (.arr t (.arr t t)) :=
      .lam ok (.lam ok q.node)
    rw [raw]
    exact .app (.app (h.append [t,t]) (ih _)) (ih _)

theorem agree {m : Tm} {k} (h : m.bound k) {ρ σ : Env}
    (e : ∀ i, i < k → ρ i = σ i) : sem (erase m) ρ = sem (erase m) σ := by
  induction m generalizing k ρ σ with
  | var i => exact e i h
  | app f x u v => simp only [erase,sem,u h.1 e,v h.2 e]
  | lam t x u =>
    funext a
    simp only [erase,sem]
    refine congrFun (u h ?_) _
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)
  | inst f t u => exact u h e
  | gen f u => exact u h e

def env := push nil.val (push top.val base)
theorem envOk : Valid env := (valid.pushD top.property).pushD nil.property

theorem bridge (q : Pair n t p l r) (k) (f : Word k → Bool) :
    sem (erase (raw t p k f)) env =
    (tree p k fun w => if f w then top else nil).val := by
  induction k with
  | zero => rw [raw,tree]; cases f () <;> rfl
  | succ k ih =>
    rw [raw,tree]
    let X := erase (raw t p k fun w => f (false,w))
    let Y := erase (raw t p k fun w => f (true,w))
    have a : sem (.app (.lam (.lam (erase p))) X) env =
        sem (.lam (erase p)) (push (sem X env) env) :=
      funext fun u => propext (betaSem _ _ (closed X envOk) u)
    change sem (.app (.app (.lam (.lam (erase p))) X) Y) env = _
    rw [sem,a]
    have b := funext fun u => propext (betaSem (erase p) (push (sem X env) env)
      (closed Y envOk) u)
    refine b.trans ?_
    unfold X Y
    rw [ih,ih]
    apply agree q.node.bound
    intro i hi
    change i < 2 at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl

theorem separate (q : Pair n t p l r) (k) (f g : Word k → Bool)
    (h : Conv (raw t p k f) (raw t p k g)) : f = g := by
  have e := sound (erase_conv h) envOk
  rw [bridge q,bridge q] at e
  exact tables q k (Subtype.ext e)

end F17.Paths
