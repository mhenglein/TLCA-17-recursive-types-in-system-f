import FrontierResearch.Stream.Case

/-! The positive shape G(X) = ∀A.A → (X → A) → A.
The one open equation below uses Y = G(N). N itself is closed. -/
namespace F17.Scott
open Tm F17.Stream

def body (t : Ty) := Ty.arr (.var 0) (.arr (.arr (t.liftAt 0) (.var 0)) (.var 0))
def G (t) := Ty.all (body t)
def alg (n y : Ty) := Ty.all (.arr (.arr (.var 0) (n.liftAt 0))
  (.arr (.arr (.var 0) (y.liftAt 0)) (.arr (G (.var 0)) (y.liftAt 0))))
def scheme (n : Ty) := Ty.arr (alg (n.liftAt 0) (.var 0)) (.arr (n.liftAt 0) (.var 0))
def recTy (n) := Ty.all (scheme n)

/-- ΛX.λj u p.ΛA.λa f.p[A] a (λw.f (j w)), with u unused. -/
def g (n : Ty) := gen (lam (.arr (.var 0) n) (lam (.arr (.var 0) (G n))
  (lam (G (.var 0)) (gen (lam (.var 0) (lam (.arr n (.var 0))
    (app (app (inst (var 2) (.var 0)) (var 1))
      (lam (.var 1) (app (var 1) (app (var 5) (var 0)))))))))))

def decode (n r) := app (inst r (G n)) (g n)

/-- No equations on closed numerals, surjectivity or naturality are assumed. -/
structure Rule (n : Ty) (c r : Tm) : Prop where
  good : n.ok 0
  code : Has 0 [] c (.arr (G n) n)
  recursor : Has 0 [] r (recTy n)
  law : Conv (app (decode n r) (app c (var 0)))
    (app (app (app (inst (g n) n) (inst ident n)) (decode n r)) (var 0))

theorem goodG {n k} (v : Ty.ok k n) : Ty.ok k (G n) :=
  ⟨Nat.zero_lt_succ k,⟨Ty.up v 0,Nat.zero_lt_succ k⟩,Nat.zero_lt_succ k⟩

theorem instanceG (n y) : Ty.put 0 y (body n) = .arr y (.arr (.arr n y) y) := by
  simp [body,Ty.put]

theorem stepTyped {n} (v : Ty.ok 0 n) : Has 0 [] (g n) (alg n (G n)) := by
  have a : Ty.ok 1 (.var 0) := Nat.zero_lt_succ 0
  have b : Ty.ok 2 (.var 0) := Nat.zero_lt_succ 1
  have o := goodG v
  simp only [alg,liftClosed v,liftClosed o]
  apply Has.gen
  apply Has.lam
  · exact ⟨a,larger v⟩
  apply Has.lam
  · exact ⟨a,larger o⟩
  apply Has.lam (goodG a)
  apply Has.gen
  apply Has.lam b
  simp only [body,liftClosed v,G]
  apply Has.lam
  · exact ⟨larger (larger v),b⟩
  apply Has.app (a := .arr (.var 1) (.var 0))
  · apply Has.app (a := .var 0)
    · rw [← instanceG (.var 1) (.var 0)]
      exact .inst (.var (by simp [body,Ty.liftAt])) b
    · exact .var rfl
  · exact .lam (show 1 < 2 from Nat.lt_succ_self 1) (.app (a := n) (.var rfl)
      (.app (a := .var 1) (.var (by simp [Ty.liftAt,liftClosed v])) (.var rfl)))

theorem specialize (n y) : Ty.put 0 y (scheme n) =
    .arr (alg n y) (.arr n y) := by
  simp [scheme,alg,G,body,Ty.put,Ty.liftAt,Ty.liftLift]

variable {n c r} (q : Rule n c r)
include q

theorem decoderTyped : Has 0 [] (decode n r) (.arr n (G n)) := by
  have h := Has.inst (b := scheme n) q.recursor (goodG q.good)
  rw [specialize] at h
  exact .app h (stepTyped q.good)

/-- The result still uses the original p, now with its branch precomposed
with the identity. Cancel that identity before performing three η steps. -/
theorem embedding : Embeds 0 (G n) n c (decode n r) := by
  refine ⟨goodG q.good,q.good,q.code,decoderTyped q,?_⟩
  apply Conv.trans q.law
  unfold g
  apply Conv.trans (Conv.app
    (Conv.app (Conv.app (Conv.betaTy _ _) .refl) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.app (Conv.beta _ _ _) .refl) .refl)
  apply Conv.trans (Conv.app (Conv.beta _ _ _) .refl)
  apply Conv.trans (Conv.beta _ _ _)
  simp [ident,Tm.put,Tm.putTy,Tm.liftAt,Tm.liftTy,Ty.put,Ty.liftAt,
    putClosed (larger q.good),liftClosed q.good]
  apply Conv.trans _ (Conv.etaTy (var 0))
  apply Conv.gen
  apply Conv.trans _ (Conv.eta (.var 0) (inst (var 0) (.var 0)))
  apply Conv.lam
  apply Conv.trans _ (Conv.eta (.arr n (.var 0)) (app (inst (var 1) (.var 0)) (var 0)))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans _ (Conv.eta n (var 0))
  apply Conv.lam
  apply Conv.app .refl
  apply Conv.trans (Conv.app (Conv.betaTy _ _) .refl)
  exact Conv.beta _ _ _

end F17.Scott
