import FrontierResearch.HiddenChoices.Menu

/-! A full permission at each of five labels bounds the outputs
of a single semantic reader by five of its actual responses. -/
namespace F17.HiddenChoices
open Pure.Model ContinuumRequests
open Growth (letter allowedLetter)
open Diagonal (code vv validVV)
open Tags (bot cb cp closedAp)
open Positions (big bigClosed)

def labels := [vv,I,letter 0,letter 1,letter 2]

theorem legal {i} (v : i ∈ labels) : Ty.ok 0 i := by
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl|rfl|rfl
  · exact validVV
  · simp [Ty.ok,I]
  all_goals exact allowedLetter _

def finite (W : Policy) := (∀ i q, W i q → i ∈ labels) ∧ ∀ i ∈ labels, W i top

def bounded (n : Nat) (q : Can) := ∃ l : List Row, l.length ≤ n ∧
  (∀ x ∈ l, good x ∧ q.holds x) ∧
  ∀ x, good x → q.holds x → x = diag bot ∨ ∃ y ∈ l, under x y

theorem goodBig : good (diag big) := fun _ => bigClosed
theorem topBound : bounded 5 top :=
  ⟨[diag big],by decide,fun _ m => by
    rw [List.mem_singleton.mp m]; exact ⟨goodBig,trivial⟩,
    fun _ _ _ => Or.inr ⟨diag big,by simp,fun _ _ _ => trivial⟩⟩

def supply (p : Row) (i : Ty) (x : Row) := act (act p (diag (code i))) x

def reads (W : Policy) (q : Can) (p : Row) :=
  ∀ i : Ty, Ty.ok 0 i → ∀ v, W i v → ∀ x, good x → v.holds x → q.holds (supply p i x)

theorem readerEq (W q p σ) :
    holds W (P (.var 0)) (extendAt 0 q σ) p ↔ reads W q p := Iff.rfl

def replies (W : Policy) (p : Row) : Can := ⟨fun z =>
  z = diag bot ∨ ∃ i : Ty, i.ok 0 ∧ ∃ v, W i v ∧
    ∃ x, good x ∧ v.holds x ∧ z = supply p i x, Or.inl rfl⟩

variable {W : Policy} {p : Row} {q : Can}

theorem gives (W p) : reads W (replies W p) p :=
  fun i o v a x u h => Or.inr ⟨i,o,v,a,x,u,h,rfl⟩

theorem restrict {x} (r : reads W q p) (h : (replies W p).holds x) : q.holds x := by
  rcases h with rfl|⟨i,o,v,a,x,u,h,rfl⟩
  · exact q.base
  exact r i o v a x u h

theorem capped (a : finite W) (g : good p) : bounded 5 (replies W p) := by
  refine ⟨labels.map (fun i => supply p i (diag big)),?_,?_,?_⟩
  · rw [List.length_map]; exact Nat.le_refl _
  · intro y h
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp h
    exact ⟨fun j => closedAp (closedAp (g j) _) _,
      gives W p i (legal v) top (a.2 i v) _ goodBig trivial⟩
  · rintro _ _ (rfl|⟨i,_,q,k,x,_,_,rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨_,List.mem_map.mpr ⟨i,a.1 i q k,rfl⟩,above
      (show under x (diag big) from fun _ _ _ => trivial) _⟩

def hidden : Can := ⟨fun x => x = diag bot ∨ ∃ i, x = edge i,Or.inl rfl⟩
def add (q : Can) : Can := ⟨fun x => q.holds x ∨ x = extra,Or.inl q.base⟩
def competitor (q : Can) := ∃ v, bounded 5 v ∧
  (∀ x, v.holds x → hidden.holds x) ∧ q = add v
def atHidden (q : Can) := q = hidden ∨ competitor q ∨ q = top

theorem alternate (a : finite W) (g : good p) (r : reads W hidden p) :
    ∃ q, competitor q ∧ reads W q p :=
  ⟨_,⟨replies W p,capped a g,fun _ u => restrict r u,rfl⟩,
    fun i o v k x u h => Or.inl (gives W p i o v k x u h)⟩

theorem canTest {q} (v : atHidden q) (u : ¬ q.holds extra) : q = hidden := by
  rcases v with h|⟨b,_,_,rfl⟩|rfl
  · exact h
  · exact False.elim (u (Or.inr rfl))
  · exact False.elim (u trivial)

end F17.HiddenChoices
