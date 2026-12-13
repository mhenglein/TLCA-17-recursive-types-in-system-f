import FrontierResearch.Lattice.Exclusion

namespace F17.Square
open Pure.Model Tags
noncomputable section


def three : World := fun i => i ≤ 3
def keep (i : Nat) : World := fun j => part i j ∨ j = 3
def rest (m : Nat) := joinD (pulse m) (pulse 2)
def triple := joinD bothTags (pulse 2)

theorem restChart {m : Nat} (le : m < 2) :
    chart three (rest m) (fun i => delta m i + delta 2 i) := by
  refine ⟨cj (cp _) (cp _),?_⟩
  intro i hi u hu
  rw [rest,obsJoin,(spike m).2 i hi u hu,(spike 2).2 i hi u hu]
  simp only [delta]; split <;> split <;> omega

theorem tripleChart :
    chart three triple (fun i => delta 0 i + delta 1 i + delta 2 i) := by
  refine ⟨cj (cj (cp _) (cp _)) (cp _),?_⟩
  intro i hi u hu
  rw [triple,obsJoin,paired.2 i hi u hu,(spike 2).2 i hi u hu]
  simp only [delta]; split <;> split <;> split <;> omega

theorem single (n m : Nat) (e : n + m = 1) :
    Tests three (n+1) (pulse n) (rest m) (delta n) (fun i => delta m i + delta 2 i) := by
  refine ⟨by unfold three; omega,spike n,restChart (by omega),(privateTests n m e).force,?_⟩
  intro i hi z ne
  unfold three at hi
  simp only [delta]; split <;> split <;> omega

theorem third : Tests three 3 (pulse 2) bothTags (delta 2) (fun i => delta 0 i + delta 1 i) := by
  refine ⟨by unfold three; omega,spike 2,paired,?_,?_⟩
  · intro p hp b
    exact demand hp b (a := .arr [token 2] (.arr [] .ground))
      (fun _ t => ⟨token 2,by simp [dom],t⟩) Ent.refl
  · intro i hi z ne
    unfold three at hi
    simp only [delta]; split <;> split <;> omega

theorem plain : Tests three 0 (point .ground) triple (fun _ => 1)
    (fun i => delta 0 i + delta 1 i + delta 2 i) := by
  refine ⟨by unfold three; omega,high,tripleChart,defaultTests.force,?_⟩
  intro i hi z _
  unfold three at hi
  simp only [delta]; split <;> split <;> split <;> omega

theorem sum {k} (h : callback three k) {p q f g} (hp : chart three p f)
    (hq : chart three q g) (e : ∀ i, f i + g i = delta 0 i + delta 1 i + delta 2 i) :
    score k .a p + score k .a q = score k .a triple + score k .a bot := by
  have eq := table h hp hq tripleChart flat (fun i _ => by rw [e,Nat.add_zero])
  have b := table h flat flat flat flat (fun _ _ => rfl)
  have s := transfer h hq hq .b
  have t := transfer h tripleChart tripleChart .c
  omega

theorem retain {k} (h : callback three k) :
    callback (keep 1) k ∨ callback (keep 2) k := by
  have low (p) : score k .a bot ≤ score k .a p :=
    monoArg (p := bot) (q := p) (fun _ z => False.elim z) _
  have up (p) : score k .a p ≤ score k .a (point .ground) := monoArg (belowHigh p) _
  have t := up triple
  rcases selectTag h with w | w | w
  · have r := sum h (spike 0) (restChart (m := 1) (by decide)) (fun _ => by omega)
    have l := low (rest 1)
    have u := w.1
    exact Or.inl (preserve h (single 0 1 rfl) ⟨u,by omega⟩ (Or.inl (Or.inr rfl)))
  · have r := sum h (spike 1) (restChart (m := 0) (by decide)) (fun _ => by omega)
    have l := low (rest 0)
    have u := w.1
    exact Or.inr (preserve h (single 1 0 rfl) ⟨u,by omega⟩ (Or.inl (Or.inr rfl)))
  · have r := sum h paired (spike 2) (fun _ => rfl)
    have b := w.2
    have l := low (pulse 2)
    have z : score k .a (point .ground) ≤ 1 := bound _
    by_cases e : score k .a (pulse 2) = score k .a bot
    · exact Or.inl (preserve h plain ⟨rfl,by omega⟩ (Or.inl (Or.inl rfl)))
    · exact Or.inl (preserve h third ⟨by omega,b⟩ (Or.inr rfl))

end
end F17.Square
