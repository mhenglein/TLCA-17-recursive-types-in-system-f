import FrontierResearch.HiddenChoices.Operation

/-! Lift a projected observation to any other signature, and
transfer a passing operation at the same signature by restricting
just the outputs. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Diagonal (code)

variable {W : Policy} {k l d : Nat} {σ τ : Assignment} {s t u : Palette} {x y : Row}
  {b : Ty} {r : Index}

theorem underTail {f p : Row} {q : Can} (z : σ k = V s u)
    (h : holds W (.arr (.var 0) (.var (k+1))) (extendAt 0 q σ) f)
    (e : holds W (P (.var 0)) (extendAt 0 q σ) p) : related q f s u ∧ reads W q p := by
  refine ⟨fun x c v => ?_,e⟩
  have a : (σ k).holds _ := h x c v
  rwa [z] at a

theorem intoTail {f : Row} {q : Can} (z : σ k = V s u) (h : related q f s u) :
    holds W (.arr (.var 0) (.var (k+1))) (extendAt 0 q σ) f := by
  intro x c v
  change (σ k).holds _
  rw [z]
  exact h x c v

theorem sameShow (u : agrees x y) (h : shows r x) : shows r y :=
  ⟨u.2.symm.trans h.1,u.1.symm.trans h.2⟩

theorem duplicate (w : prepared W) (a : operation k l d b) (g : equalAway l d σ τ)
    (v : σ k = V s u) (z : τ k = V t u) (m : agrees x y)
    (e : reaches W b σ x r) : reaches W b τ y r := by
  induction b generalizing k l σ τ x y with
  | var => exact sameShow m e
  | arr _ _ _ ih =>
    obtain ⟨f,c,p,h⟩ := e
    obtain ⟨f',c',b,p'⟩ := imitateArg w.1 a.1 g v z c p
    exact ⟨f',c',p',ih a.2 g v z (sameAct m b) h⟩
  | all b ih =>
    obtain ⟨i,o,q,h,j⟩ := e
    rcases a with a|a
    · subst b
      obtain ⟨f,c,p,x',c',p',b⟩ := j
      obtain ⟨n,r'⟩ := underTail v p p'
      obtain ⟨f',d',u',q',h',e',l'⟩ := imitate w c c' ⟨q,h,n,r'⟩ t
      exact ⟨i,o,q',h',f',d',intoTail z e',x',c',l',
        sameShow (sameAct (sameAct (sameAct m (sameRow _)) u') (sameRow _)) b⟩
    exact ⟨i,o,q,h,ih a (ContinuumRequests.under g q) v z (sameAct m (sameRow _)) j⟩

theorem retain (a : operation k l d b) (g : equalAway l d σ τ)
    (v : σ k = V s s) (z : τ k = V s u) (m : contains u s)
    (h : holds W b σ x) (e : contains (reaches W b τ x) u) : holds W b τ x := by
  induction b generalizing k l σ τ x with
  | var i =>
    change i = k at a
    subst i; simp only [holds,z,v] at h ⊢
    exact keep h e
  | arr _ _ _ ih =>
    intro y c p
    have b : holds W _ σ y := transferArg a.1 (fun _ k => (g _ k).symm) z v m p
    exact ih a.2 g v z (h y c b) (fun _ t => e _ ⟨y,c,p,t⟩)
  | all b ih =>
    intro i o q k'
    rcases a with a|a
    · subst b
      intro f c p y c' p'
      obtain ⟨n,l'⟩ := underTail z p p'
      have d' := intoTail v (q:=q) (f:=f) (W:=W)
        (fun x u j => enlarge m (n x u j))
      have d : (σ k).holds _ := h i o q k' f c d' y c' l'
      rw [v] at d
      change (τ k).holds _
      rw [z]
      exact keep d (fun _ b => e _ ⟨i,o,q,k',f,c,p,y,c',p',b⟩)
    exact ih a (ContinuumRequests.under g q) v z (h i o q k')
      (fun _ b => e _ ⟨i,o,q,k',b⟩)

theorem promote (a : operation k l d b) (g : equalAway l d σ τ)
    (v : σ k = V s u) (z : τ k = V s t) (m : contains u t)
    (h : reaches W b σ x r) : reaches W b τ x r := by
  induction b generalizing k l σ τ x with
  | var => exact h
  | arr _ _ _ ih =>
    obtain ⟨y,c,p,e⟩ := h
    exact ⟨y,c,transferArg a.1 g v z m p,ih a.2 g v z e⟩
  | all b ih =>
    obtain ⟨i,o,q,k',e⟩ := h
    refine ⟨i,o,q,k',?_⟩
    rcases a with a|a
    · subst b
      obtain ⟨f,c,p,y,c',p',j⟩ := e
      obtain ⟨n,l'⟩ := underTail v p p'
      exact ⟨f,c,intoTail z (fun x u j => enlarge m (n x u j)),y,c',l',j⟩
    exact ih a (ContinuumRequests.under g q) v z e

end F17.HiddenChoices
