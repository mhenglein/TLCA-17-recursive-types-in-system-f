import FrontierResearch.NegChoices.Isolate

/-! Mutual induction on positive and negative positions. A positive
argument needs a bound on its extracted answer. A negative one
supplies a pointwise bound on the whole value outside the band. -/
namespace F17.NegChoices
open Pure.Model Arrays
open Tags (ap cp)
open Rows (apBelow same)
open Fibre (hi)

theorem aux {k s t b f x} (a : bounded k s b x)
    (e : limits b (answer k (.arr s t) f)) : limits b (answer k t (act f x)) :=
  (a.and e).imp fun m h i o z v => h.2 i o z
    ((lookFin k t (m,some i) Tags.Boundary.finId).mono
      (apBelow (same (f (m,some i))) (h.1 i o)) v)

theorem compare {W k} (a : Alphabet W k) (p : Tree) (b : Lists) :
    (polar true p → ∀ {n x}, good x → test W full p n x →
      limits (plus b n.sets) (answer k p x) → test W (band b) p n x) ∧
    (polar false p → ∀ {n f}, good f → test W (band b) p n f →
      test W full p n f ∧ bounded k p (plus b n.sets) f) := by
  induction p with
  | base =>
    constructor
    · intro _ _ _ _ g v; exact ⟨g,v⟩
    intro _ _ _ _ h
    exact ⟨h.1,h.2.imp fun _ z i o t v => False.elim (z i o t v)⟩
  | arr s t l r =>
    constructor
    · intro u n f c h e m j x d v
      obtain ⟨g,y⟩ := l.2 u.1 d v
      exact r.1 u.2 (goodAct c x) (h m j x d g) (aux y (shift j e))
    intro u n f c h
    constructor
    · intro m _ x d v
      obtain ⟨w,z⟩ := ((tests a fullStable s).2 u.1 v).2
      have g : test W (band b) s (join n w) x :=
        l.1 u.1 d (fullTime v) (grow z fun _ _ j =>
          List.mem_append_right _ (List.mem_append_right _ j))
      exact fullTime (r.2 u.2 (goodAct c x) (h _ (advance n w) x d g)).1
    apply arrowBound c
    intro v
    have g := l.1 u.1 (focusGood v) ((focusIsolated v).testAt W s n) (focusOff v _)
    exact (r.2 u.2 (goodAct c _) (h n (stay _) _ (focusGood v) g)).2
  | poly p ih =>
    constructor
    · intro z; cases z.1
    intro u n f c h
    have use := (freeTerm a).mp h
    constructor
    · apply (freeTerm a).mpr
      intro m e t v x d
      exact (ih.2 u.2 (goodAct (goodAct c _) _) (use m e t v x d)).1
    apply polyBound c a
    intro t v
    exact (ih.2 u.2 (goodAct (goodAct c _) _)
      (use n (stay _) t v (diag hi) (fun _ => cp _))).2

/-- The interpretation of a negative domain is independent of the
additional predicates permitted at the same sequence of letters. -/
theorem domainTransfer {k W U n b x} (a : Alphabet W k) (d : Alphabet U k)
    (s : Domain) (c : good x) (h : test U (band b) s.val n x) :
    test W full s.val n x ∧ bounded k s.val (plus b n.sets) x :=
  (compare a _ b).2 s.property c ((samePolicy a d _ _ _ _).mpr h)

end F17.NegChoices
