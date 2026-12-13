import FrontierResearch.OffSpine.Mixed

/-! A single fixed list of inputs. Only the length of the finite
lookup term depends on the support capacity. -/
namespace F17.OffSpine.Routing
open Ty (var arr)

def L (b : Ty) := Ty.all (arr (var 0) (S (b.liftAt 0)))
def G (b : Ty) := L (arr b (arr b b))
def W (b : Ty) := S (arr (S b) b)
def U (b : Ty) := arr (S b) b
def inputs (b t : Ty) :=
  arr (H b) (arr (L b) (arr (W b) (arr (G b) (arr (G b) (arr (G b)
    (arr (G b) (arr (G b) (arr (U b) t))))))))
def J (x : Ty) := Ty.all (inputs (var 0) (arr (x.liftAt 0) (var 0)))
def V (d : Ty) := Ty.all (arr (J (var 0)) (arr (arr (var 0) (d.liftAt 0))
    (arr (var 0) (d.liftAt 0))))
def carrier := Ty.all (arr (V (var 0)) (var 0))

/- j is the number of command binders, with j≥1 in scan.
Term indices starting at j are s,d,c,a,u,z,x,f,g5,g4,g3,g2,g1,w,l,h.
Type indices starting at j are D,C,A,B. -/
def value (j p : Nat) := Tm.app (.inst (.var j) (var (j+p))) (.var (j+p+1))
def test (j g p : Nat) (x y : Tm) :=
  Tm.app (.app (.app (.inst (.app (.inst (.var (j+g)) (var 0)) (.var 0))
    (var (j+p))) (.var (j+p+1))) x) y
def route (j : Nat) (rest : Tm) :=
  test j 12 2 (test j 11 1 (test j 10 0
    (test j 9 2 (value j 2) (test j 8 2 (value j 1) (value j 0))) rest) rest) rest

def scan (j : Nat) : Nat → Tm
  | 0 => value j 2
  | n+1 => route j (.app (.app (.inst (.var (j+13)) (var 0)) (.var 0))
      (.gen (.lam (var 0) (scan (j+1) n))))

structure Frame (j : Nat) (Γ : List Ty) : Prop where
  mark : Γ[0]? = some (var 0)
  send : Γ[j]? = some (S (var (j+3)))
  elem : ∀ p, p < 3 → Γ[j+p+1]? = some (var (j+p))
  gate : ∀ g, 8 ≤ g → g ≤ 12 → Γ[j+g]? = some (G (var (j+3)))
  step : Γ[j+13]? = some (W (var (j+3)))

theorem push {j Γ} (h : Frame j Γ) :
    Frame (j+1) (var 0 :: Γ.map (Ty.liftAt 0)) := by
  constructor
  · rfl
  · simp [h.send,S,Ty.liftAt]
  · intro p a
    rw [show j+1+p+1 = j+p+1+1 by omega]
    simp [h.elem p a,Ty.liftAt,Nat.add_right_comm]
  · intro g a b
    rw [show j+1+g = j+g+1 by omega]
    simp [h.gate g a b,G,L,S,Ty.liftAt]
  · simp [h.step,W,S,Ty.liftAt]

theorem valueTyped {j Γ} (h : Frame j Γ) (p) (a : p < 3) :
    Has (j+5) Γ (value j p) (var (j+3)) := by
  have u := Has.inst (a := var (j+p)) (n := j+5) (b := arr (var 0) (var (j+4)))
    (Has.var (h.send)) (by simp [Ty.ok]; omega)
  exact Has.app u (Has.var (h.elem p a))

theorem testTyped {j Γ} (h : Frame j Γ) (g p) (a : 8 ≤ g) (b : g ≤ 12) (c : p < 3)
    {x y} (l : Has (j+5) Γ x (var (j+3))) (r : Has (j+5) Γ y (var (j+3))) :
    Has (j+5) Γ (test j g p x y) (var (j+3)) := by
  have q : Has (j+5) Γ (.var (j+g)) (G (var (j+3))) := .var (h.gate _ a b)
  have u := Has.app (Has.inst (a := var 0) q (by simp [Ty.ok])) (Has.var h.mark)
  have t := Has.inst (a := var (j+p)) u (by simp [Ty.ok]; omega)
  exact Has.app (Has.app (Has.app t (Has.var (h.elem p c))) l) r

theorem scanTyped {j Γ} (h : Frame j Γ) (n) :
    Has (j+5) Γ (scan j n) (var (j+3)) := by
  induction n generalizing j Γ with
  | zero => exact valueTyped h 2 (by decide)
  | succ n ih =>
    have w : Has (j+5) Γ (.var (j+13)) (W (var (j+3))) := .var h.step
    have t := Has.app (Has.inst (a := var 0) w (by simp [Ty.ok])) (Has.var h.mark)
    have v := Has.app t (Has.gen (Has.lam (by simp [Ty.ok]) (ih (push h))))
    have endAt := testTyped h 9 2 (by decide) (by decide) (by decide)
      (valueTyped h 2 (by decide)) (testTyped h 8 2 (by decide) (by decide) (by decide)
        (valueTyped h 1 (by decide)) (valueTyped h 0 (by decide)))
    exact testTyped h 12 2 (by decide) (by decide) (by decide)
      (testTyped h 11 1 (by decide) (by decide) (by decide)
        (testTyped h 10 0 (by decide) (by decide) (by decide) endAt v) v) v


def dispatch (n : Nat) := Tm.gen (.lam (var 0) (.gen (.lam (var 0)
    (.app (.var 14) (.lam (S (var 3)) (.app (.var 7)
      (.gen (.lam (var 0) (scan 1 n)))))))))

/- In the reader body the variables are a,u,z,x,f,g5,g4,g3,g2,g1,w,l,h. -/
def invoke (n : Nat) :=
  let start := Tm.app (.app (.inst (.var 2) (var 1)) (.var 12)) (dispatch n)
  let more := Tm.app (.app (.app (.app start (.var 10)) (.var 9)) (.var 8)) (.var 7)
  Tm.app (.app (.app (.app more (.var 6)) (.var 5)) (.var 4)) (.var 0)

def read (n : Nat) := Tm.gen (.lam (J (var 0)) (.lam (arr (var 0) (var 1))
  (.lam (var 0) (invoke n))))
def ask (n : Nat) :=
  let b := var 0
  Tm.gen (.lam (H b) (.lam (L b) (.lam (W b) (.lam (G b) (.lam (G b) (.lam (G b)
    (.lam (G b) (.lam (G b) (.lam (U b) (.lam carrier (.app (.inst (.var 0) b) (read n))))))))))))
def build (n : Nat) := Tm.lam carrier (.gen (.lam (V (var 0))
  (.app (.app (.app (.inst (.var 0) carrier) (ask n))
    (.lam carrier (.app (.inst (.var 0) (var 0)) (.var 1)))) (.var 1))))

def ctx := [carrier, U (var 0), G (var 0), G (var 0), G (var 0), G (var 0), G (var 0),
  W (var 0), L (var 0), H (var 0)]
def args (Γ : List Ty) :=
  var 0 :: arr (var 0) (var 1) :: J (var 0) :: (ctx ++ Γ).map (Ty.liftAt 0)

theorem dispatchTyped (Γ n) : Has 3 (args Γ) (dispatch n) (L (var 1)) := by
  refine Has.gen (Has.lam (by simp [Ty.ok]) (Has.gen (Has.lam (by simp [Ty.ok]) ?_)))
  refine Has.app (a := U (var 3)) (.var rfl) (.lam ?_ ?_)
  · simp [S,Ty.ok,Ty.liftAt]
  refine Has.app (a := S (var 3)) (.var rfl) (.gen (.lam (by simp [Ty.ok]) ?_))
  apply scanTyped (j := 1)
  constructor
  · rfl
  · rfl
  · intro p h
    have a : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases a with rfl|rfl|rfl <;> rfl
  · intro g a b
    have h : g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  · rfl

theorem invokeTyped (Γ n) : Has 3 (args Γ) (invoke n) (var 1) := by
  have z : Has 3 (args Γ) (.var 2) (J (var 0)) := .var rfl
  have q := Has.inst (a := var 1) z (by simp [Ty.ok])
  have h := Has.app (Has.app q (.var (i := 12) rfl)) (dispatchTyped Γ n)
  have g := Has.app (Has.app (Has.app (Has.app h (.var (i := 10) rfl))
    (.var (i := 9) rfl)) (.var (i := 8) rfl)) (.var (i := 7) rfl)
  exact Has.app (Has.app (Has.app (Has.app g (.var rfl)) (.var rfl)) (.var rfl)) (.var rfl)

theorem readTyped (Γ n) : Has 2 (ctx ++ Γ) (read n) (V (var 0)) := by
  refine Has.gen (Has.lam ?_ (Has.lam ?_ (Has.lam ?_ (invokeTyped Γ n)))) <;>
    simp [J,inputs,H,L,G,W,U,S,Ty.liftAt,Ty.ok]

theorem well (n) : carrier.ok n := by
  simp [carrier,V,J,inputs,H,L,G,W,U,S,Ty.liftAt,Ty.ok]

theorem askTyped (Γ n) : Has 1 Γ (ask n) (J carrier) := by
  apply Has.gen
  repeat' apply Has.lam
  all_goals try simp [H,L,G,W,U,S,Ty.liftAt,Ty.ok,well]
  have x : Has 2 (ctx ++ Γ.map (Ty.liftAt 0)) (.var 0) carrier := .var rfl
  exact Has.app (Has.inst (a := var 0) x (by simp [Ty.ok])) (readTyped _ _)

theorem typed (n) : Has 0 [] (build n) (arr carrier carrier) := by
  refine Has.lam (well 0) (Has.gen (Has.lam ?_ ?_))
  · simp [V,J,inputs,H,L,G,W,U,S,Ty.liftAt,Ty.ok]
  have v : Has 1 [V (var 0),carrier] (.var 0) (V (var 0)) := .var rfl
  have q := Has.inst (a := carrier) v (well 1)
  have z := askTyped [V (var 0),carrier] n
  exact Has.app (Has.app (Has.app q z) (.lam (well 1)
    (.app (.inst (b := arr (V (var 0)) (var 0)) (.var rfl) (by simp [Ty.ok])) (.var rfl)))) (.var rfl)

end F17.OffSpine.Routing
