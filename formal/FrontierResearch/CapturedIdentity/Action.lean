import FrontierResearch.CapturedIdentity.Pair

/-! Coordinatewise calculation of the three adapters. -/
namespace F17.CapturedIdentity
open SwappedModels ErasedArguments Pure.Model
open Tags (bot cb codes)

open FiniteSpecialisation.Relative (a b)

def raw (t) := val t empty empty
theorem validRaw (t) : valid (raw t) := validVal _ clean clean

theorem skip {t u} (p : Has 0 [] t u) (ξ ρ x) :
    val t ξ (front x ρ) = val t ξ ρ := by
  simpa only [Stream.still p] using upTm t 0 x ξ ρ
theorem skipType {t u} (p : Has 0 [] t u) (ξ ρ x) :
    val t (front x ξ) ρ = val t ξ ρ := by
  simpa only [(Stream.typeFree p).1] using upTy t 0 x ξ ρ

def compose (f j) :=
  val (.lam a (.app (.var 1) (.app (.var 2) (.var 0)))) empty (front f (front j empty))
def flow (f k) := val (adapter O (.var 5)) empty (front k (front f empty))

theorem vCompose {f j} (g : valid f) (v : valid j) : valid (compose f j) :=
  validVal _ clean ((clean.ext v).ext g)

theorem vFlow {f k} (g : valid f) (v : valid k) : valid (flow f k) :=
  validVal _ clean ((clean.ext g).ext v)

theorem comp (f j) {x} (c : valid x) : act (compose f j) x = act f (act j x) := by
  rw [compose,lam _ _ _ _ c]; rfl

def invoke (k X j r p) := act (act (act (act k X) j) r) p

theorem flowAt (f k) {X j r p} (c : valid X) (v : valid j) (u : valid r) (z : valid p) :
    invoke (flow f k) X j r p = invoke k X (compose f j) r p := by
  rw [invoke,flow,adapter,gen _ _ _ c,lam _ _ _ _ v,lam _ _ _ _ u,lam _ _ _ _ z]
  rfl

theorem rewriteFlow (u f ξ k ρ g)
    (h : ∀ X j r p x,
      val f (front X ξ) (front x (front p (front r (front j (front k ρ))))) = g) :
    val (adapter u f) ξ (front k ρ) = flow g k := by
  unfold flow adapter
  simp only [val,h]
  rfl

theorem sendAt {f l} (p : Has 0 [] f l) (u v) {x t k}
    (cx : valid x) (ct : valid t) (ck : valid k) :
    act (act (act (raw (send u v f)) x) t) k = act (act x t) (flow (raw f) k) := by
  rw [raw,send,lam _ _ _ _ cx,gen _ _ _ ct,lam _ _ _ _ ck,val]
  have h := rewriteFlow u f (front t empty) k (front x empty) (raw f) (by
    intros; simp only [skip p,skipType p]; rfl)
  rw [h]; rfl

def first (y) := act (act y zero) (raw fst)
def second (y) := act (act y zero) (raw snd)
def put (x) := act (raw pack) x
def out (s x) := act (raw (unpack s)) x

theorem take (x t) {k} (cx : valid x) (ct : valid t) (ck : valid k) :
    act (act (put x) t) k = act (act k x) (raw ident) := by
  rw [put,raw,pack,lam _ _ _ _ cx,gen _ _ _ ct,lam _ _ _ _ ck]; rfl

theorem fstAt {x y} (cx : valid x) (cy : valid y) : act (act (raw fst) x) y = x := by
  rw [raw,fst,lam _ _ _ _ cx,lam _ _ _ _ cy]; rfl

theorem sndAt {x y} (cx : valid x) (cy : valid y) : act (act (raw snd) x) y = y := by
  rw [raw,snd,lam _ _ _ _ cx,lam _ _ _ _ cy]; rfl

theorem idAt {x} (cx : valid x) : act (raw ident) x = x := by
  rw [raw,ident,lam _ _ _ _ cx]; rfl

theorem plain {x} (cx : valid x) : out false x = first x := by
  simp only [out,raw,unpack,Bool.false_eq_true,if_false,lam _ _ _ _ cx]; rfl

theorem capture {x t k} (cx : valid x) (ct : valid t) (ck : valid k) :
    act (act (out true x) t) k = act (act (first x) t) (flow (second x) k) := by
  simp only [out,raw,unpack,if_true,lam _ _ _ _ cx,gen _ _ _ ct,lam _ _ _ _ ck]
  rw [val,rewriteFlow O _ _ _ _ (second x) (by intros; rfl)]
  rfl

end F17.CapturedIdentity
