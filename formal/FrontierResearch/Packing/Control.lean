import FrontierResearch.Packing.Split
import FrontierResearch.Axes.Programs
import FrontierResearch.Tags.Bound

/-! Inhabited control, variable occurrences, nonisomorphism and the
specific open equation which fails at the empty answer type. -/
namespace F17.Packing
open Tm F17.Stream F17.Stream.Church

def leaves : Ty → Nat
  | .var _ => 1
  | .arr a b => leaves a + leaves b
  | .all b => leaves b

/-- In the source words below every binder binds a leaf in the immediately
following variable or in the immediate domain of an arrow. -/
def direct : Ty → Prop
  | .var _ => True
  | .arr a b => direct a ∧ direct b
  | .all b => (b = .var 0 ∨ ∃ c, b = .arr (.var 0) c) ∧ direct b

theorem wordStats {r} (v : Ty.ok 0 r) (m) :
    Tags.count (word r m) = Tags.count r + m ∧
    leaves (word r m) = leaves r + m ∧ (direct r → direct (word r m)) := by
  induction m with
  | zero => exact ⟨rfl,rfl,id⟩
  | succ m ih =>
    simp only [word,P,liftClosed (wordOk v m),Tags.count,leaves,direct]
    exact ⟨by omega,by omega,fun h => ⟨.inr ⟨_,rfl⟩,trivial,ih.2.2 h⟩⟩

theorem noBoth {r} (v : Ty.ok 0 r) (m) :
    ¬ Axes.Isomorphic 0 (word r (m+1)) (storeTy r) := by
  rintro ⟨_,_,u,h⟩
  have e := Axes.invariant u h
  rw [(wordStats v _).1] at e
  simp [storeTy,Tags.count] at e

theorem iOk : Ty.ok 0 I := F17.Stream.Example.okI
theorem inhabit (m) : ∃ x, Has 0 [] x (word I m) ∧
    Has 0 [] (app (enc I m) x) (storeTy I) := by
  have h : ∃ x, Has 0 [] x (word I m) := by
    induction m with
    | zero => exact ⟨ident,.gen (.lam (Nat.zero_lt_succ _) (.var rfl))⟩
    | succ m ih =>
      obtain ⟨x,v⟩ := ih
      exact ⟨_,.app (Ktyped (wordOk iOk m)) v⟩
  obtain ⟨x,u⟩ := h
  exact ⟨x,u,.app (encHas iOk m) u⟩

theorem exampleTen :
    Embeds 0 (word I 10) (storeTy I) (enc I 10) (dec I 10) ∧
    total (word I 10) = 11 ∧ total (storeTy I) = 5 ∧
    leaves (word I 10) = 12 ∧ leaves (storeTy I) = 11 ∧
    direct (word I 10) ∧ ¬ Axes.Isomorphic 0 (word I 10) (storeTy I) :=
  ⟨embedding iOk 10,rfl,rfl,rfl,rfl,(wordStats iOk 10).2.2
    ⟨.inr ⟨_,rfl⟩,trivial,trivial⟩,noBoth iOk 9⟩

theorem oOk : Ty.ok 0 O := Nat.zero_lt_succ 0

theorem openFails :
    ¬ Conv (app (push O (var 0) (var 2)) (app next (var 1))) (app (var 2) (var 1)) :=
  fun e => Church.impossible (h := pushLine O) (z := zero)
    ⟨nOk,nOk,numeral 0,Church.typed,pushHas oOk,atNum oOk _ _ 0,e⟩

theorem forward {n a b e c d f g} (u : Embeds n a b c d) (w : Embeds n b e f g) :
    Embeds n a e (comp a f c) (comp e d g) := by
  refine ⟨u.source,w.target,compTyped u.source w.code u.code,
    compTyped w.target u.decode w.decode,?_⟩
  apply Conv.trans (compApply u.decode.bound w.decode.bound _)
  apply Conv.trans _ u.left
  exact .app .refl ((Conv.app .refl (compApply w.code.bound u.code.bound _)).trans
    (w.atTerm _))

/-- Any reverse embedding into a word would send the next word
back into that same word. This is already impossible for simple answers. -/
theorem noReverse {r} (v : Ty.ok 0 r) (h : Tags.eligible r) (m c d) :
    ¬ Embeds 0 (storeTy r) (word r m) c d := by
  have e : Tags.eligible (word r m) := by
    induction m with
    | zero => exact h
    | succ j ih =>
      simp only [word,P,liftClosed (wordOk v j),Tags.eligible]
      exact ⟨trivial,ih⟩
  intro w
  exact Tags.noEmbedding e (forward (embedding v (m+1)) w)

end F17.Packing
