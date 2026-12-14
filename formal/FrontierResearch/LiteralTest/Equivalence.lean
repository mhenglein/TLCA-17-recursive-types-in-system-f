import FrontierResearch.LiteralTest.Term

namespace F17.Layered.LiteralTest
open Pure.Model
open Tags (Can ap absD bot cb cp codes initial constFin closedAbs eval)
open Diagonal (code key other differs base)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint (N closedN)
open F17.Layered.Rows

abbrev passes (R : Can → Can) (v : D) (t : Ty) (x : D) :=
  Rows.holds (Rows.policy R v) t initial seed init x

/-- For any closed output, upper membership of one closed term already
implies the very output membership needed for instantiation. -/
theorem necessary {R v} (cv : Closed v) (test : passes R v ty (raw N term)) :
    passes R v N v := by
  let A := Rows.pred (Rows.policy R v) N initial seed init
  apply Classical.byContradiction
  intro no
  have bad : omitId.holds
      (run (run (run (run (raw N term) bot (code (other N))) bot (code (other N)))
        bot selectN) bot identUp) := by
    refine test (other N) (differs N).1 0 _ _ A (Rows.other R v A)
      (other N) (differs N).1 0 _ _ omitId (Rows.other R v omitId)
      bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) selectN closedSelect ?_
      bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) identUp ci ?_
    · intro t _ i d e q w b c _ _ f cf pf
      rw [select]
      split
      · next et =>
        subst t
        rw [idAt c cf]
        change f ≠ identUp
        intro eq
        subst f
        have sub : ∀ x, Closed x → q.holds x → A.holds x := by
          intro x cx hx
          have p := pf bot cb (name d).base (fun i => (e i).base) x cx hx
          rw [idAt cb cx] at p
          exact p
        rcases w.2.2 rfl with ⟨_,_,h⟩ | ⟨u,k,ok,h⟩
        · exact no (sub v cv h)
        exact Rows.outside ok v k (sub _ (u.closed k) h)
      · simp only [run,Tags.apBot]
        exact omitId.base
    intro b c _ _ x cx hx
    rw [idAt c cx]
    have fixN : N = N.liftAt 0 := rfl
    rw [fixN,Rows.weaken,fixN,Rows.weaken] at hx
    exact hx
  rw [computed] at bad
  exact bad rfl

theorem sufficient {R v} (h : passes R v N v) :
    ∀ m t, Has 0 [] m t → passes R v t (raw N m) := by
  intro m t p
  have initialOK : Rows.choices (Rows.policy R v) (base N) Stream.Raw.empty initial seed init :=
    fun _ => ⟨0,.var 0,rfl,rfl,Rows.other _ _ _⟩
  exact Rows.typing (fun p => p.1) (Rows.readyAt h) p (Diagonal.legalBase _) initialOK .nil
    ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩ (by intro i a h; simp at h)

theorem equivalence {R v} (cv : Closed v) :
    passes R v ty (raw N term) ↔ passes R v N v :=
  ⟨necessary cv,fun h => sufficient h _ _ typed⟩

theorem allClosed {R v} (cv : Closed v) :
    passes R v ty (raw N term) ↔ ∀ m t, Has 0 [] m t → passes R v t (raw N m) :=
  ⟨fun h => sufficient (necessary cv h),fun h => h _ _ typed⟩

end F17.Layered.LiteralTest
