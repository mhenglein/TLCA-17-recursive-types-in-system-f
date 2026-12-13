import FrontierResearch.OffSpine.SparseTyping

namespace F17.OffSpine.Sparse
open Pure.Model Arrays Transfer
open Diagonal (code other)
open Tags (cb bot)
open Ty (var)
open Branching (J2 V2 N2)

variable {y : Row} {i : Ty} {n : Stage} {p : Pred} {q : Can}

theorem extract {x} (a : Safe q n (lift x)) : q.holds n x := by
  let b : Inputs := fun _ => Stream.Raw.empty
  let l : Table := fun _ _ => N2
  have v : EnvOK q n b := by
    refine ⟨fun _ => Stream.Raw.valid,?_⟩
    intro k t _ z _
    change q.holds n (act (act (diag bot) (markTag t)) z)
    rw [actBot,actBot]; exact q.base _
  exact a.1 n (stay _) b l v (fun _ _ => okN2)

theorem transferJ {σ τ z} (v : rel (tests y i) (J2 (var 0)) (ext 0 p σ) none n (lift z)) :
    holds (big y) (J2 (var 0)) (extendAt 0 (down p) τ) n z := by
  intro m e t _ b g l f h c a j0 w op co ho s u x d r
  rcases g.2.1 with rfl|⟨j,rfl⟩
  · trivial
  by_cases eq : b = top
  · subst b; trivial
  have test : tests y i (some b) (const j) (Answer b) := by
    by_cases h : j = i
    · subst j; exact .inr (.inl ⟨rfl,rfl,g,eq⟩)
    exact .inl ⟨_,rfl,h,g.1⟩
  have h1 := v (some b) (.inl rfl) _ e _ _ test (some b) (here _) _ f
    (lift h) (raised c _) (liftH c a i _) (some b) (here _) _ w (lift op) (raised co _)
    (liftBinary ho _ _) (some b) (here _) _ u (lift x) (raised d _)
    (p.mono (show reach none (some b) from .inl rfl) (stay s)
      (show p.mem none s (lift x) from r))
  exact extract (x := act (act (act (act z (markTag (fixed j))) h) op) x) (n := s) (q := b) h1

theorem transferK {σ τ k} (v : rel (tests y i) (Ty.arr (var 0) (var 1))
    (ext 0 p (ext 0 (root q) σ)) none n (lift k)) :
    holds (big y) (Ty.arr (var 0) (var 1)) (extendAt 0 (down p) (extendAt 0 q τ)) n k := by
  intro m e x c a
  have d := v none (here _) m e (lift x) (raised c _) a
  exact d rfl _ rfl

theorem toBase {v} (r : reach v none) : v = none := r.elim id id

/-- No syntactic case split on the hidden instance. If its interpreted
predicate is used at the base, its projection is already permitted there. -/
theorem liftV {f σ} (h : holds (big y) (V2 (var 0)) (extendAt 0 q initial) n f) (i) :
    rel (tests y i) (V2 (var 0)) (ext 0 (root q) σ) none n (lift f) := by
  intro w _ m e t p a v r l d z cz hz b s j u k ck hk c g o b0 x cx hx
  change (root q).mem c o _
  intro eq
  subst c
  have e1 := toBase g; subst b
  have e2 := toBase s; subst v
  have e3 := toBase r; subst w
  obtain ⟨A,rfl,_,wA⟩ := a
  obtain ⟨z0,z1,rfl⟩ := lower cz
  obtain ⟨k0,k1,rfl⟩ := lower ck
  obtain ⟨x0,x1,rfl⟩ := lower cx
  have valid : validTag (fixed A) := wA.1
  have out := h m e (fixed A) valid _ wA l d z0 z1 (transferJ hz)
    j u k0 k1 (transferK hk) o b0 x0 x1 hx
  intro y0 hy
  have exactRow : act (act (act (act f (markTag (fixed A))) z0) k0) x0 = y0 :=
    funext fun j => congrFun (congrFun (congrFun hy j) Stream.Raw.empty) (Diagonal.base N2)
  rw [← exactRow]; exact out

theorem constructorPasses {a c} (p : Has 0 [] c (.arr a N2)) (y n) :
    holds (big y) N2 initial n (diag (Diagonal.start N2 (Finite.mark N2 c))) := by
  intro m _ t _ q v l d f cf h
  rcases v.2.1 with rfl|⟨b,rfl⟩
  · trivial
  obtain ⟨i,e,bne⟩ := Rows.either [] b
  have test : tests y i none (const b) (root q) := by
    refine ⟨b,rfl,bne,?_⟩
    rw [downRoot]; exact v
  have w := atBase (y := y) e p none (here _) m (beginAt _) zero (zeroSound _)
    (bottom _ _ _ _ _) none (here _) m (stay _) _ _ test none (here _) l d
    (lift f) (raised cf _) (liftV h i)
  exact w rfl _ rfl

end F17.OffSpine.Sparse
