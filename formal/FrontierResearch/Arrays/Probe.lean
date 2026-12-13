import FrontierResearch.Arrays.Handler

/-! A missing word may vary in every copy. Its first letters give
one allowed sequence of tags and its suffixes give one selector. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code key hit)
open Tags (cp bot ap eval apBot)
open Rows (probe probeClosed second first solo ask)
open Finite (words)

def requests (l : List Path) (k : Lists) : Lists := fun m => words (k m) (most l + 1)
def witness (l : List Path) (k : Lists) (i : Ty) : Row :=
  fun j => solo (probe (paths l) (requests l k j.1) i) j.2

theorem witnessGood (l k i) : good (witness l k i) :=
  fun _ => Rows.soloGood (probeClosed _ _ _) _

theorem absent {W k l n b} (a : Alphabet W k) (v : ∀ m, (k m).Nodup)
    (e : Rate (most l) b) :
    ∃ s, word k (most l + 1) s ∧ Soon (fun m => s m ∉ plus b (Stage.sets n) m) := by
  obtain ⟨r,c⟩ := (e.add (n.cost.up (Nat.zero_le _))).spare v a.length
  have h (m) : ∃ i ∈ requests l k m, r ≤ m → i ∉ plus b n.sets m := by
    by_cases p : r ≤ m
    · obtain ⟨i,t,y⟩ := c m p
      exact ⟨i,t,fun _ => y⟩
    have g : 0 < (requests l k m).length := by
      rw [requests,Finite.size,a.length]
      exact Nat.pow_pos (by unfold size; omega)
    exact ⟨_,List.getElem_mem g,fun u => False.elim (p u)⟩
  exact ⟨fun m => Classical.choose (h m),fun m => (Classical.choose_spec (h m)).1,
    ⟨r,fun m => (Classical.choose_spec (h m)).2⟩⟩

theorem missing {W k l σ n b f} (a : Alphabet W k) (v : ∀ m, (k m).Nodup)
    (e : Rate (most l) b)
    (h : holds W (.all (body l)) (extendAt 0 (band b) σ) n f) :
    Soon (fun m => ∃ s ∈ requests l k m, ¬ ask (paths l) (f (m,none)) s (key s)) := by
  obtain ⟨s,u,y⟩ := absent (n := n) a v e
  have z := u
  obtain ⟨t,w,g,d,rfl⟩ := splitWord u
  have r := h n (stay _) t (a.valid _ g) top (a.total _ g)
    n (stay _) (selector l w) (fun _ => Rows.selectClosed _ _) (selectPasses a d _ _)
    n (stay _) _ goodBot (basic _ _ _ _)
    n (stay _) _ goodBot trivial
  have p := invisible (show (band b).holds n _ from r)
  exact (y.and p).imp fun m q => ⟨_,z m,q.2 _ q.1⟩

theorem quiet {b n} {x : Row} (v : Soon (fun m => ∀ j, x (m,j) = bot)) :
    (band b).holds n x := by
  have a : linked x := v.imp fun m h => by
    rw [h]; exact ⟨fun u => u,fun _ u => False.elim u⟩
  have e (s) : limits s x := v.imp fun m h i _ => by
    unfold off;rw [h];exact fun _ u => u
  exact ⟨⟨a,start,e _⟩,e _⟩

theorem evaluate {l k i t f m u} (c : good f) :
    act (act (witness l k i) (markTag (fixed t))) f (m,none) u ↔
    code t (key i) ∧ ∀ s ∈ requests l k m, ask (paths l) (f (m,none)) s (key s) := by
  change ap (ap (probe (paths l) (requests l k m) i) (code t)) (f (m,none)) u ↔ _
  rw [probe,eval (first _ _ _) (show Closed (code t) from cp _),eval (second _ _ _ _) (c _)]
  exact Iff.rfl

theorem aux (l k i t) (f : Row) (m j) :
    act (act (witness l k i) (markTag t)) f (m,some j) = bot :=
  (congrArg (fun y => ap y (f (m,some j))) (apBot (code (t m)))).trans (apBot _)

theorem witnessPasses {W k i l σ n} (a : Alphabet W k) (v : ∀ m, (k m).Nodup)
    (constant : ∀ t q, W t q → q = top ∨ ∃ r, t = fixed r)
    (small : ∀ q, W (fixed i) q → reduced (most l) q) :
    holds W (N l) σ n (witness l k i) := by
  intro r _ t _ q b m _ f c h
  rcases constant t q b with rfl|⟨t,rfl⟩
  · trivial
  by_cases e : t = i
  · subst t
    rcases small q b with rfl|⟨z,d,rfl⟩
    · trivial
    apply quiet
    apply (missing a v d h).imp
    rintro m ⟨s,u,p⟩ j
    cases j with
    | some => exact aux _ _ _ _ _ _ _
    | none =>
      funext y; apply propext
      exact ⟨fun g => False.elim (p (((evaluate c).mp g).2 s u)),fun g => False.elim g⟩
  suffices p : act (act (witness l k i) (markTag (fixed t))) f = diag bot by
    rw [p]; exact q.base _
  funext j
  rcases j with ⟨r,_|j⟩
  · funext y; apply propext
    exact ⟨fun g => False.elim (e ((hit _ _).mp ((evaluate c).mp g).1)),fun g => False.elim g⟩
  exact aux _ _ _ _ _ _ _

end F17.Arrays
