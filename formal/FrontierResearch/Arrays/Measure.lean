import FrontierResearch.Arrays.Path

/-! Read a word using the fixed test at ordinary arguments
and the greatest argument after each choice of type. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code)
open Tags (ap bot cp)
open Rows (Below apBelow same)
open Fibre (hi)
open Finite (words)

def word (k : Lists) (d : Nat) (s : Letters) := ∀ m, s m ∈ words (k m) d

theorem splitWord {k d s} (v : word k (d+1) s) :
    ∃ a u, over k a ∧ word k d u ∧ s = fun m => Ty.arr (a m) (u m) := by
  have h := fun m => Finite.step.mp (v m)
  let a := fun m => Classical.choose (h m)
  have b := fun m => Classical.choose_spec (h m)
  exact ⟨a,(fun m => Classical.choose (b m).2),fun m => (b m).1,
    fun m => (Classical.choose_spec (b m).2).1,
    funext fun m => (Classical.choose_spec (b m).2).2.symm⟩

def run : Path → Slot → Ty → D → D
  | .stop, _, _, f => f
  | .arg t p, j, s, f => run p j s (ap f (peak t j))
  | .poly p, j, .arr a s, f => run p j s (ap (ap f (code a)) hi)
  | .poly _, _, _, _ => bot

theorem runMono (p j u) {x y} (h : Below x y) :
    Below (run p j u x) (run p j u y) := by
  induction p generalizing u x y with
  | stop => exact h
  | arg t p ih => exact ih u (apBelow h (same _))
  | poly p ih =>
    cases u with
    | arr a s => exact ih s (apBelow (apBelow h (same _)) (same _))
    | _ => exact same bot

theorem measured {W k p n f s} (a : Alphabet W k) (h : passes W full p n f)
    (v : word k (depth p) s) :
    full.holds n (fun j => run p j (s j.1) (f j)) := by
  induction p generalizing s f with
  | stop => exact h
  | arg t p ih =>
    exact ih (h n (stay _) (peak t) (peakGood _) ((tests fullStable _).1 n)) v
  | poly p ih =>
    obtain ⟨t,u,b,g,rfl⟩ := splitWord (d := depth p) v
    exact ih (h n (stay _) t (a.valid _ b) _ (a.total _ b) n (stay _)
      (diag hi) (fun _ => cp _) trivial) g

end F17.Arrays
