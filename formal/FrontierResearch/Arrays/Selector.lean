import FrontierResearch.Arrays.Transfer

/-! Old selectors ignore the actual type of each ordinary
argument. A single sequence of words works for the entire table. -/
namespace F17.Arrays
open Pure.Model
open Diagonal (code)
open Tags (bot cb cp eval absD constFin)
open Tags.Boundary (finId)
open Rows (read readFin takeAt ignoreAll ignoredFin select)

theorem reads {k W q n p f s} (a : Alphabet W k) (h : passes W q p n f)
    (v : word k (depth p) s) :
    q.holds n (fun j => read (path p) (s j.1) (f j)) := by
  induction p generalizing s f with
  | stop => exact h
  | arg t p ih => exact ih (h n (stay _) _ goodBot (empty q t n)) v
  | neg t p ih => exact ih (h n (stay _) _ goodBot (NegChoices.emptyTest W q t.val n)) v
  | poly p ih =>
    obtain ⟨t,u,b,g,rfl⟩ := splitWord (d := depth p) v
    exact ih (h n (stay _) t (a.valid _ b) _ (a.total _ b) n (stay _)
      _ goodBot trivial) g

theorem ignored {W q n l fs} (u : All W q n l fs) (y : Row) {x} (h : good x) :
    act (give (fun j => ignoreAll (paths l) (y j)) fs) x = y := by
  induction l generalizing fs with
  | nil =>
    cases fs with
    | nil => exact funext fun j => eval (constFin _) (h j)
    | cons => contradiction
  | cons p l ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have e : act (fun j => ignoreAll (paths (p::l)) (y j)) f =
          fun j => ignoreAll (paths l) (y j) :=
        funext fun j => eval (constFin _) (u.1 j)
      rw [give,e,ih u.2.2]

theorem selects {W k q n l fs s x} (a : Alphabet W k) (m : word k (most l) s)
    (u : All W q n l fs) (h : good x) :
    q.holds n (act (give (fun j => takeAt (s j.1) (paths l)) fs) x) := by
  induction l generalizing fs with
  | nil =>
    cases fs with
    | nil =>
      change q.holds n (act (diag bot) x)
      rw [actBot]; exact q.base _
    | cons => contradiction
  | cons p l ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have r : paths (p::l) = path p :: paths l := rfl
      rw [give]
      change word k (max (depth p) (most l)) s at m
      by_cases b : most l ≤ depth p
      · have e : act (fun j => takeAt (s j.1) (paths (p::l))) f =
            fun j => ignoreAll (paths l) (read (path p) (s j.1) (f j)) := by
          funext j
          simp only [act,r,takeAt,if_pos (show Rows.most (paths l) ≤ Rows.depth (path p) from b)]
          exact eval (ignoredFin _ (readFin _ _ finId)) (u.1 j)
        rw [e,ignored u.2.2 (fun j => read (path p) (s j.1) (f j)) h]
        rw [Nat.max_eq_left b] at m
        exact reads a u.2.1 m
      · have e : act (fun j => takeAt (s j.1) (paths (p::l))) f =
            fun j => takeAt (s j.1) (paths l) := by
          funext j
          simp only [act,r,takeAt,if_neg (show ¬ Rows.most (paths l) ≤ Rows.depth (path p) from b)]
          exact eval (constFin _) (u.1 j)
        rw [e]
        rw [Nat.max_eq_right (by omega)] at m
        exact ih m u.2.2

def selector (l : List Path) (s : Letters) : Row := fun j => select (paths l) (s j.1)

theorem selectPasses {W k l s} (a : Alphabet W k) (v : word k (most l) s) (σ n) :
    holds W (query l) σ n (selector l s) := by
  intro m _ t _ q _
  rw [manyTest]
  intro r _ fs u x c _
  have e : act (selector l s) (markTag t) = fun j => takeAt (s j.1) (paths l) :=
    funext fun j => eval (constFin _) (show Closed (code (t j.1)) from cp _)
  rw [e]; exact selects a v u c

end F17.Arrays
