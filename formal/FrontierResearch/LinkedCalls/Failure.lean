import FrontierResearch.LinkedCalls.Path

namespace F17.LinkedCalls
open Pure.Model Diagonal Probes BoundArguments
open Tags (extendAt ap cp eval)
open Instances (sign)

variable {n : Ty} {w : D} {τ : Assign} {σ : Tags.Assignment} {ρ : Env}
    {k : Nat} {Γ : List Ty} {f x : Tm} {a b : Ty}

def eventually (n w τ σ ρ t m) :=
  ∃ d, ∀ i, test n τ d i → weak n w i τ σ ρ t m

theorem fromMain (p : holds (main n w) a σ (val f (coded τ) ρ)) :
    eventually n w τ σ ρ a f :=
  ⟨0,fun _ _ => (sandwich (fun _ _ h => h.1) _ _ _).2 p⟩

theorem loss (h : Context n w Γ τ σ ρ) (p : Form false k Γ f a)
    (e : eventually n w τ σ ρ a f) (miss : ¬ holds (main n w) a σ (val f (coded τ) ρ)) :
    Lost n w τ σ ρ k Γ f a := by
  obtain ⟨d,good⟩ := e
  obtain ⟨i,u⟩ := available h.bounded n d
  exact ⟨p,miss,fun s => miss ((recover _ _ i _ _ _).2 s (good i u))⟩

def ready (n w τ σ ρ k Γ m t) :=
  eventually n w τ σ ρ t m ∧
    (¬ holds (main n w) t σ (val m (coded τ) ρ) → Path n w τ σ ρ k Γ m t)

theorem good (p : holds (main n w) a σ (val f (coded τ) ρ)) : ready n w τ σ ρ k Γ f a :=
  ⟨fromMain p,fun u => False.elim (u p)⟩

theorem byType (o : Ty.ok 0 n) (e : w ≠ Fibre.hi) (h : Context n w Γ τ σ ρ)
    (p : Form false k Γ f (.all b)) (s : Ty.ok k a)
    (miss : ¬ external n a b) (z : ready n w τ σ ρ k Γ f (.all b)) :
    ready n w τ σ ρ k Γ (.inst f a) (Ty.put 0 a b) := by
  have next : eventually n w τ σ ρ (Ty.put 0 a b) (.inst f a) := by
    obtain ⟨d,y⟩ := z.1
    refine ⟨max d (width a),?_⟩
    intro i v
    unfold weak
    rw [val,packed h.legal]
    exact LinkedCalls.applyAt e v.1 h.legal h.agrees v.2.1
      (v.lower (Nat.le_max_right _ _)).2.2 (fun _ _ j => False.elim (Nat.not_lt_zero _ j))
      miss (y i (v.lower (Nat.le_max_left _ _)))
  refine ⟨next,?_⟩
  intro no
  have gone := loss h (p.inst s) next no
  by_cases pass : holds (main n w) (.all b) σ (val f (coded τ) ρ)
  · rw [val,packed h.legal,Diagonal.substitute] at no
    have c : critical n false a b := Classical.byContradiction fun bad =>
      no (permit o e (later := false) (fun z => by contradiction) h.legal h.agrees bad pass)
    have j : fill τ a 0 = n := Classical.byContradiction fun bad =>
      no (pass _ (filledClosed h.legal _ _) _ (fun eq => False.elim (bad eq)))
    exact .first p pass c j gone
  exact .inst (z.2 pass) gone

theorem byTerm (e : w ≠ Fibre.hi) (h : Context n w Γ τ σ ρ)
    (p : Form false k Γ f (.arr a b)) (s : Form true k Γ x a)
    (miss : ¬ contains (external n) k Γ x) (no : ¬ live n w k Γ f x)
    (z : ready n w τ σ ρ k Γ f (.arr a b)) (px : holds (main n w) a σ (val x (coded τ) ρ)) :
    ready n w τ σ ρ k Γ (.app f x) b := by
  have cx := closedVal x (valid τ) h.valid
  by_cases pass : holds (main n w) b σ (val (.app f x) (coded τ) ρ)
  · exact good pass
  have path := z.2 (fun y => pass (y _ cx px))
  have next : eventually n w τ σ ρ b (.app f x) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨d,y⟩ := z.1
    have many (l) : ∃ i, test n τ l i ∧ weak n w i τ σ ρ (.arr a b) f ∧
        (¬ strong n w i τ σ ρ a x) ∧ ¬ weak n w i τ σ ρ b (.app f x) := by
      have counter : ∃ i, test n τ (max d l) i ∧ ¬ weak n w i τ σ ρ b (.app f x) :=
        Classical.byContradiction fun u =>
          bad ⟨_,fun i t => Classical.byContradiction fun g => u ⟨i,t,g⟩⟩
      obtain ⟨i,v,j⟩ := counter
      have q := y i (v.lower (Nat.le_max_left _ _))
      exact ⟨i,v.lower (Nat.le_max_right _ _),q,fun u => j (q _ cx u),j⟩
    obtain ⟨i,v,_,j,_⟩ := many (limit x)
    apply no
    refine ⟨τ,σ,ρ,a,b,h,path,s,px,pass,fun check => j ((recover n w i a _ _).1 check px),?_,many⟩
    apply Classical.byContradiction
    intro quiet
    apply j
    refine (argument e v.1 s v.2.2 quiet miss h.legal h.agrees v.2.1 h.valid h.zero ?_).1
    intro r t g
    have u := h.matchesEnv _ _ g
    exact ⟨(sandwich (fun _ _ m => m.1) _ _ _).2 u,fun _ => u⟩
  exact ⟨next,fun u => .app path (loss h (.app p s) next u)⟩

end F17.LinkedCalls
