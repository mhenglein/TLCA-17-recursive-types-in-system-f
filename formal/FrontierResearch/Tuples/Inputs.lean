import FrontierResearch.Tuples.Words

namespace F17.Words
open Pure.Model Square
open Tags (World codes bot cb ap apBot point cp token supply miss privateToken val closedVal closedAp sound)
noncomputable section


def series : Nat → Ty
  | 0 => .var 0
  | n+1 => P (series n)
def body (n) := Ty.arr (.arr (series n) (.var 0)) (.var 0)
def carrier (n) := Ty.all (body n)

def run (p : Row) (w : Word) (xs : Slot → Args) : Row :=
  fun j => read w (p j) (xs j)

def inputs (W : World) (n : Nat) (c : Square.Can) (p : Row) :=
  ∀ s : Word, s.length = n → usable W s →
    ∀ xs : Slot → Args, (∀ j, valid (xs j)) → c.holds (run p s xs)
def callbacks (W n c) (k : Row) :=
  ∀ p, good p → inputs W n c p → c.holds (act k p)

theorem ignore {x y : Args} (s : Word) (p) (e : ∀ i, i < s.length → x i = y i) :
    read s p x = read s p y := by
  induction s generalizing p with
  | nil => rfl
  | cons i t ih =>
    rw [read,read,e t.length (by simp)]
    exact ih _ (fun k hk => e _ (by simp; omega))

theorem instanceTest (W extra n c σ p) :
    holds (tests W extra) (series n) (extendAt 0 c σ) p ↔ inputs W n c p := by
  induction n generalizing p with
  | zero =>
    constructor
    · intro h s l _ xs _
      have e := List.eq_nil_of_length_eq_zero l; subst s; exact h
    · intro h; exact h [] rfl (by simp [usable]) (fun _ => empty) (fun _ => ve)
  | succ n ih =>
    rw [series,testP]
    simp only [ih]
    constructor
    · intro h s l u xs v
      cases s with
      | nil => contradiction
      | cons i s =>
        exact h i (u _ (by simp)) (fun j => xs j s.length) (fun j => v j _) s
          (Nat.succ.inj l) (fun a m => u _ (List.mem_cons_of_mem _ m)) xs v
    · intro h i hi x hx s l u xs v
      let ys := fun j k => if k = s.length then x j else xs j k
      have g : ∀ j, valid (ys j) := by
        intro j k; unfold ys; split
        · exact hx j
        · exact v j k
      have a : usable W (i::s) := by
        intro j m; rcases List.mem_cons.mp m with rfl|t
        · exact hi
        · exact u j t
      have b := h (i::s) (by simp [l]) a ys g
      have e : run p (i::s) ys = run (atTag p i x) s xs := by
        funext j
        simp only [run,read,atTag]
        have y : ys j s.length = x j := by simp [ys]
        rw [y]
        exact ignore s _ (by intro k hk; simp [ys, Nat.ne_of_lt hk])
      rw [e] at b
      exact b

theorem bodyTest (W extra n c σ y) :
    holds (tests W extra) (body n) (extendAt 0 c σ) y ↔
      ∀ k, good k → callbacks W n c k → c.holds (act y k) := by
  unfold body
  simp only [holds,instanceTest]
  rfl

theorem stable {W n p} (h : inputs W n answer p) {s : Word} (l : s.length = n)
    (u : usable W s) (j x) (hx : valid x) :
    bit (read s (p j) x) = bit (read s (p j) empty) := by
  let args (a b c d : Args) : Slot → Args
    | .a => a
    | .b => b
    | .c => c
    | .d => d
  have e : balance (run p s (fun _ => empty)) := h s l u _ (fun _ => ve)
  have step (a b c d) (ha : valid a) (hb : valid b) (hc : valid c) (hd : valid d) :
      balance (run p s (args a b c d)) :=
    h s l u _ (by intro t; cases t <;> assumption)
  simp only [balance,run] at e
  cases j
  · have g := step x empty empty empty hx ve ve ve
    simp only [balance,run,args] at g; omega
  · have g := step empty x empty empty ve hx ve ve
    simp only [balance,run,args] at g; omega
  · have g := step empty empty x empty ve ve hx ve
    simp only [balance,run,args] at g; omega
  · have g := step empty empty empty x ve ve ve hx
    simp only [balance,run,args] at g; omega

end
end F17.Words
