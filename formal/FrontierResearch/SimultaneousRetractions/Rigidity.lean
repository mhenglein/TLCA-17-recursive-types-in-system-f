import FrontierResearch.SimultaneousRetractions.Structure

namespace F17.SimultaneousRetractions
open Pure.Model ContinuumRequests
open Tags (ap closedAp finAp constFin)
open Tags.Boundary (finId)
open Diagonal (key)

def cross (g f : Row) (s : Slot) (n : Nat) := ap (g s) (ap (f s) (mark n))

theorem preserved {i j : Colour} {A B C f g}
    (u : Presents i A) (v : Presents j B) (cf : good f)
    (l : maps B C f) (r : maps C A g)
    (tags : ∀ k, k < 3 → shows k (cross g f .main k))
    (zero : shows 0 (cross g f left 0)) : i = j := by
  have step (k) (hk : k < 3) (n) :
      ∃ m, cross g f left n = mark m ∧
        cross g f right (operation j k n) = mark (operation i k m) := by
    have h := l _ (tripleGood _ _ _) (v.has k hk n)
    exact u.only _ (r _ (fun s => closedAp (cf s) _) h) k hk (tags k hk)
  have eq (n) : cross g f left n = cross g f right n := by
    obtain ⟨m,a,b⟩ := step 0 (by decide) n
    exact a.trans b.symm
  have fixed (n) : cross g f left n = mark n := by
    induction n with
    | zero =>
      obtain ⟨m,a,_⟩ := step 0 (by decide) 0
      rw [a] at zero
      rwa [(marked _ _).mp zero] at a
    | succ n ih =>
      obtain ⟨m,a,b⟩ := step 1 (by decide) n
      have p := distinct (a.symm.trans ih)
      subst m
      exact (eq _).trans b
  funext n
  apply propext
  obtain ⟨m,a,b⟩ := step 2 (by decide) n
  have p := distinct (a.symm.trans (fixed n))
  subst m
  have e : bit j n = bit i n :=
    distinct ((fixed (bit j n)).symm.trans ((eq _).trans b))
  exact (bitOne i n).symm.trans (e ▸ bitOne j n)

abbrev Sample := List Tok × List Tok × List Tok × List Tok

def number (a : Sample) :=
  pair (list a.1) (pair (list a.2.1) (pair (list a.2.2.1) (list a.2.2.2)))

theorem inject {a b : Sample} (h : number a = number b) : a = b := by
  obtain ⟨f,g⟩ := parts h
  obtain ⟨x,y⟩ := parts g
  obtain ⟨z,t⟩ := parts y
  exact Prod.ext (unique _ _ f) (Prod.ext (unique _ _ x) (Prod.ext (unique _ _ z) (unique _ _ t)))

def witnesses (f g : Row) (s : Slot) (n : Nat) (l : List Tok) :=
  Fits (ap (f s) (mark n)) l ∧ ∀ x, Fits x l → shows n (ap (g s) x)

theorem sample {A B f g} (h : through A B f g) (s n) : ∃ l, witnesses f g s n l := by
  have r : ap (g s) (ap (f s) (mark n)) = mark n :=
    congrFun (h.2.2.2.2 (diag (mark n)) (fun _ => closedMark _)) s
  have d : Tags.Fin (fun x => read (ap (g s) x)) :=
    finAp (finAp (finAp (constFin _) finId) (constFin _)) (constFin _)
  exact d _ _ (show shows n (ap (g s) (ap (f s) (mark n))) by rw [r]; exact (marked _ _).mpr rfl)

def evidence (f g : Row) (a : Sample) :=
  witnesses f g .main 0 a.1 ∧ witnesses f g .main 1 a.2.1 ∧
  witnesses f g .main 2 a.2.2.1 ∧ witnesses f g left 0 a.2.2.2

theorem noCommon {B : Colour → Can} (p : ∀ i, Presents i (B i)) (A : Can) :
    ¬ ∀ i, ∃ f g, through (B i) A f g := by
  intro retract
  obtain ⟨f,h⟩ := Classical.axiomOfChoice retract
  obtain ⟨g,t⟩ := Classical.axiomOfChoice h
  have data (i) : ∃ a, evidence (f i) (g i) a := by
    obtain ⟨a,h₀⟩ := sample (t i) .main 0
    obtain ⟨b,h₁⟩ := sample (t i) .main 1
    obtain ⟨c,h₂⟩ := sample (t i) .main 2
    obtain ⟨d,h₃⟩ := sample (t i) left 0
    exact ⟨(a,b,c,d),h₀,h₁,h₂,h₃⟩
  obtain ⟨w,u⟩ := Classical.axiomOfChoice data
  obtain ⟨i,j,ne,e⟩ := collision (fun i => number (w i))
  have x := u i
  have y := u j
  rw [inject e] at x
  apply ne
  apply preserved (p i) (p j) (t j).1 (t j).2.2.1 (t i).2.2.2.1
  · intro k hk
    match k with
    | 0 => exact x.1.2 _ y.1.1
    | 1 => exact x.2.1.2 _ y.2.1.1
    | 2 => exact x.2.2.1.2 _ y.2.2.1.1
    | k+3 => omega
  exact x.2.2.2.2 _ y.2.2.2.1

end F17.SimultaneousRetractions
