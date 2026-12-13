import FrontierResearch.Hidden.Raw

/-! Test the iterator with one tag on each side, both bottom.
Every candidate containing (bottom,bottom) is available at that tag. -/
namespace F17.Hidden
open Pure.Model Positions
open Tags (bot cb ap apBot cp point token supply miss)

def base : Policy Unit where
  left := fun _ => bot
  right := fun _ => bot
  allow := fun _ _ => True
  validLeft := fun _ => cb
  validRight := fun _ => cb
  defaultTag := fun _ => ⟨(),trivial,rfl,rfl⟩

def tip := point (token 1)
theorem tipClosed : Closed tip := cp _

def rect (x y : D) : Can :=
  ⟨fun u v => (u = bot ∧ v = bot) ∨ (u = x ∧ v = y),Or.inl ⟨rfl,rfl⟩⟩

theorem tips {a} (w : Closed a) (e : ¬ a Tok.ground) :
    ap (ap tip bot) a = bot := by
  have m : ¬ Fits a [.ground] := fun h => e (h _ (by simp))
  exact (congrArg (fun z => ap z a) (supply [] (token 0) cb (by simp [Fits]))).trans
    (miss _ _ w m)

theorem high {a} (w : Closed a) (e : a Tok.ground) : a = big :=
  funext fun b => propext ⟨fun _ => trivial,fun _ => w (Square.greatest b) e⟩

theorem tipAt : ap (ap tip bot) big = point .ground := by
  rw [tip,token,supply _ _ cb (by simp [Fits]),token,supply _ _ bigClosed]
  exact fun _ _ => trivial

theorem different (f) : ¬ check base (M f) σ tip bot := by
  let eq : Can := ⟨Eq,rfl⟩
  intro h
  have k : check base (step f) (insertAt 0 eq σ) big big := by
    intro i a _ g g' _ _ _ x x' _ _ _
    change ap (ap (ap big _) _) _ = ap (ap (ap big _) _) _
    simp [bigAp]
  have r : ap (ap tip bot) big = ap (ap bot bot) big :=
    h () eq trivial _ _ bigClosed bigClosed k
  rw [tipAt,apBot,apBot] at r
  exact show bot .ground from r ▸ (show point .ground .ground from Ent.refl)

end F17.Hidden
