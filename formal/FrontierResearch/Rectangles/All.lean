import FrontierResearch.Rectangles.Extra

namespace F17.Rectangles
open Pure.Model Square Fibre Instances
open Tags (ap codes)

variable {A : Type} {m : Nat} {l : List Can}

theorem oneTag (ok : TableOK l) {σ : A → A → Assignment} (s : Family σ)
    (b : Ty) (i : Nat)
    (ih : ∀ {B : Type} {τ : B → B → Assignment}, Family τ →
      Uniform (fun p q => interp (allow m l) b (τ p q))) :
    ∃ R : A × D → A × D → Prop, FiniteRows R ∧
    ∀ p q x, (∀ d, d ∈ l ∨ Extra m least d →
      holds (allow m l) b (extendAt 0 d (σ p q)) (act x (diag (codes.get i)))) ↔
        R (p,x .a) (q,x .b) := by
  let clause (d : {d // d ∈ l}) :=
    extraTests i @ih 0 s (fixed (ok.all _ d.property).1)
  have list := allList l.attach (fun d => (clause d).choose)
    (fun d _ => (clause d).choose_spec.1)
  obtain ⟨_,u,v⟩ := extraTests i @ih m s (fixed readyLeast.1)
  refine ⟨_,list.combine u And,fun p q x => ?_⟩
  constructor
  · intro h
    refine ⟨?_,
      (v _ _ _).mp (fun d a => h d (.inr a))⟩
    intro j _
    apply ((clause j).choose_spec.2 p q x).mp
    intro d a; cases a
    exact h _ (.inl j.property)
  · rintro ⟨h,g⟩ d (a|a)
    · let j : {d // d ∈ l} := ⟨d,a⟩
      exact ((clause j).choose_spec.2 p q x).mpr (h j (List.mem_attach _ j)) d (.stop _ _)
    · exact (v p q x).mpr g d a

theorem uniformType (ok : TableOK l) (t : Ty)
    {σ : A → A → Assignment} (s : Family σ) :
    Uniform (fun p q => interp (allow m l) t (σ p q)) := by
  induction t generalizing A with
  | var i => exact s i
  | arr a b ha hb => exact (ha s).arrow (hb s)
  | all b ih =>
    let R (i : Nat) := (oneTag ok s b i @ih).choose
    have spec (i : Nat) := (oneTag ok s b i @ih).choose_spec
    refine ⟨_,allList (List.range 4) R (fun i _ => (spec i).1),fun p q x => ?_⟩
    constructor
    · intro h i a
      exact ((spec i).2 p q x).mp (fun d r => h i d
        ⟨Nat.le_of_lt_succ (List.mem_range.mp a),r⟩)
    · intro h i d a
      exact ((spec i).2 p q x).mpr (h i (List.mem_range.mpr (Nat.lt_succ_of_le a.1))) d a.2

theorem smallType (m) (ok : TableOK l) (t : Ty) {ρ : Assignment}
    (s : ∀ j, small (ρ j)) : small (interp (allow m l) t ρ) :=
  (uniformType (m := m) ok t (σ := fun _ _ : Unit => ρ)
    (fun j => fixed (s j))).specialize () ()

end F17.Rectangles
