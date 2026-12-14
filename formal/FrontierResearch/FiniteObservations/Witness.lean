import FrontierResearch.FiniteObservations.Typing

/-! A successful decoder computation gives a finite list of tokens
in the actual encoding. One list works for all branching alphabets and
plans. No computable choice of lists is assumed. -/
namespace F17.FiniteObservations
open Pure.Model
open SwappedModels (Row valid zero vz fill fillValid fillFin copy act actValid actFin feed feedFin
  feedClosed feedBot same front add next EnvR good val lam gen validVal validTag tag empty clean
  mapTerm mappedValid inverse lit litValid)
open Tags (bot cb point cp)


def action (e : Tm) := act (val e empty empty)

theorem unaffected {m k} (h : Tm.bound k m) (ξ : EnvR) {ρ σ : EnvR}
    (u : ∀ i, i < k → ρ i = σ i) : val m ξ ρ = val m ξ σ := by
  induction m generalizing k ξ ρ σ with
  | var i => exact u i h
  | app _ _ a b => simp only [val,a h.1 _ u,b h.2 _ u]
  | inst _ _ e => simp only [val,e h _ u]
  | gen _ a => exact congrArg SwappedModels.abstractR (funext fun _ => a h _ u)
  | lam _ _ a =>
    apply congrArg SwappedModels.abstractR
    funext x
    apply a h
    rintro (_|i) l
    · rfl
    exact u i (by omega)

theorem constant {m t} (h : Has 0 [] m t) (x) :
    val m empty (front x empty) = val m empty empty :=
  unaffected h.bound _ (by simp)

theorem asMap {m t} (h : Has 0 [] m t) (x) : action m x = mapTerm m x := by
  rw [mapTerm,constant h];rfl

theorem validAction (m x) : valid (action m x) := actValid (validVal _ clean clean) _

theorem cancel {s t e d} (l : Embeds 0 s t e d) {x} (c : valid x) :
    action d (action e x) = x := by
  have p := inverse l c
  rw [constant l.decode] at p
  rw [asMap l.code]
  exact p

theorem monotone {x y : Row} (h : ∀ i, below (x i) (y i)) (m i) :
    below (action m x i) (action m y i) := by
  change below (feed (i+1) _ x) (feed (i+1) _ y)
  suffices ∀ n f g, below f g → below (feed n f x) (feed n g y) from
    this (i+1) _ _ (fun _ a => a)
  intro n
  induction n with
  | zero => exact fun _ _ l => l
  | succ n ih =>
    rintro f g r
    apply ih
    rintro a ⟨us,p,q⟩
    exact ⟨us,r _ p,fun _ v => h n _ (q _ v)⟩

def reads (n : Nat) (tokens : List Tok) (x : Row) := Fits (x n) tokens
def input (n : Nat) (tokens : List Tok) := fill zero n (hull tokens)
theorem validInput (n ts) : valid (input n ts) := fillValid vz _ (closedHull _)
theorem inputReads (n ts) : reads n ts (input n ts) := by
  simp only [reads,input,fill]
  exact fun _ h => member h

def cert (e d : Tm) (n : Nat) (ts qs : List Tok) :=
  let y := action e (input n ts)
  reads n qs y ∧ ∀ z, Fits z qs → reads n ts (action d (fill y n z))

theorem existsCert {s t e d} (l : Embeds 0 s t e d) (n ts) :
    ∃ qs, cert e d n ts qs := by
  let x := input n ts
  let y := action e x
  let f := fun z => action d (fill y n z) n
  have a : Tags.Fin f := actFin (x := fun z => fill y n z)
    (copy _) (fillFin (copy _) n Tags.Boundary.finId) _
  have b : Fits (f (y n)) ts := by
    have h : fill y n (y n) = y := by
      funext i; unfold fill; split
      · subst i; rfl
      rfl
    rw [show f (y n) = action d y n by simp [f,h]]
    unfold y
    rw [cancel l (validInput _ _)]
    exact inputReads _ _
  exact many (p := f) (a (y n)) ts b


variable {ι : Type}

def admits (n) (W : Plan ι) (t ts) := Fits (atRoot t n W init).label ts

theorem atInput (n) (W : Plan ι) (t ts) :
    pass n W t init (input n ts) ↔ admits n W t ts := by
  constructor
  · intro h a v
    exact root h a (inputReads n ts a v)
  intro h
  exact isolated (t := t) (σ := init) (hullBelow (atRoot _ _ _ _).closed h)

theorem run {m s t} (h : Has 0 [] m (.arr s t)) {n} {W : Plan ι} {x}
    (c : valid x) (u : pass n W s init x) : pass n W t init (action m x) := by
  rw [asMap h]
  exact encodes h c u

theorem lowerSafe {e s t} (h : Has 0 [] e (.arr s t)) (n) (W : Plan ι) (ts qs)
    (u : admits n W t qs) :
    pass n W t init (fill (action e (input n ts)) n (hull qs)) := by
  rintro (_|⟨i,p⟩) l
  · simpa [fill,interp,build,viewNil,subNil,Bound.holds] using
      (hullBelow (atRoot t n W init).closed u)
  have v : pass (n-(i::p).length) (sub (i::p) W) s init (input n ts) := by
    apply changeBelow (allZero _ _ _ _)
    intro k hk
    have ne : k ≠ n := by simp at l hk; omega
    simp [input,fill,ne]
  have ne : n-(i::p).length ≠ n := by simp at l ⊢; omega
  rw [show fill (action e (input n ts)) n (hull qs) (n-(i::p).length) = _
    from if_neg ne]
  exact root (run h (validInput _ _) v)

theorem iffAt {s t e d n ts qs} (c : Has 0 [] e (.arr s t)) (h : Has 0 [] d (.arr t s))
    (f : cert e d n ts qs) (W : Plan ι) : admits n W s ts ↔ admits n W t qs := by
  constructor
  · intro u a v
    exact root (run c (validInput _ _) ((atInput _ _ _ _).mpr u)) a (f.1 a v)
  intro b a v
  have k := lowerSafe c n W ts qs b
  have r := run h (fillValid (validAction _ _) _ (closedHull _)) k
  exact root r a (f.2 (hull qs) (fun _ w => member w) a v)

end F17.FiniteObservations
