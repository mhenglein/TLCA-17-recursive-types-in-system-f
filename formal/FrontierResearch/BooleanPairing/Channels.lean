import FrontierResearch.BooleanPairing.Signal
namespace F17.BooleanPairing.Signal
open Pure.Model Square F17.Stream Orbit
open F17.Positions (big bigClosed bigAp)
open Tags (bot cb ap apBot val closedAp)

def response (v n : D) := ap (ap v n) bot
def seen (v n : Row) := observe (act v n)
def packed (p : Tm) (x y : Row) : Row := fun j => join p (x j) (y j)

theorem pairTest {p l r} (q : Pair 0 T p l r) {b} (k : Fixed b) {x y}
    (u : good x) (v : good y) (a : H b T x) (d : H b T y) : H b T (packed p x y) := by
  apply typing k q.pair Raw.valid (fun j => valid (u j) (v j))
    (fun _ => ⟨0,⟨rfl,fun _ e => e⟩,rfl⟩)
  intro i w h
  match i with
  | 0 => simp at h; subst w; exact d
  | 1 => simp at h; subst w; exact a
  | j+2 => simp at h

theorem test {b v n} (h : H b T v) (g : good n) (r : H b Church.N n) :
    b.holds (seen v n) := ztest.mp (h _ g r)

theorem absent {b} : H b T (diag bot) := basic _ _ _

theorem darkProbe {a b c d}
    (ha : a = bot ∨ a = probe) (hb : b = bot ∨ b = probe)
    (hc : c = bot ∨ c = probe) (hd : d = bot ∨ d = probe) :
    H dark T (row a b c d) := by
  intro n gn h
  apply ztest.mpr
  have eq : run n (diag bot) (diag bot) = diag bot :=
    (numeral.mp h) dark (fun _ v => v) (diag bot) (fun _ => cb)
      (fun x _ _ => actBot x) (diag bot) (fun _ => cb) dark.base
  have one (j : Slot) (x : D) (e : x = bot ∨ x = probe) : response x (n j) = bot := by
    rcases e with rfl|rfl
    · simp [response,apBot]
    · rw [response,probeAt (gn j)]
      have u : app3 (n j) bot bot = bot := congrFun eq j
      funext a; apply propext; change app3 (n j) bot bot .ground ↔ False; rw [u]; rfl
  exact ext (one .a a ha) (one .b b hb) (one .c c hc) (one .d d hd)

theorem mixedProbe : H mixed T (row probe bot big bot) := by
  intro n gn _
  apply ztest.mpr
  have u : response probe (n .a) = bot ∨ response probe (n .a) = big := by
    rw [response,probeAt (gn .a)]; exact detectCases _
  have v : response big (n .c) = big := by simp [response,bigAp]
  rcases u with h|h
  · exact Or.inr (Or.inr (Or.inr (ext h (by simp [observe,act,row,apBot,extra]) v
      (by simp [observe,act,row,apBot,extra]))))
  · exact Or.inr (Or.inr (Or.inl (ext h (by simp [observe,act,row,apBot,side]) v
      (by simp [observe,act,row,apBot,side]))))

theorem channels : H splitC T red ∧ H splitC T blue := by
  constructor <;> intro n gn _ <;> apply ztest.mpr
  · have k := bases.2.2.2 red (Or.inr (Or.inl rfl))
    rw [k n]; exact Or.inr (Or.inl (k _))
  · have k := bases.2.2.2 blue (Or.inr (Or.inr rfl))
    rw [k n]; exact Or.inr (Or.inr (k _))

theorem ne : big ≠ bot := fun e => show bot .ground from e ▸ (show big .ground from trivial)

theorem noProbe : ¬ H small T (row probe bot bot bot) := by
  intro h
  have n : H small Church.N signal := full bases.1 _ (σ := fun _ => small)
    (fun _ _ v => v) _ (Or.inr rfl)
  have u : response probe big = big := by
    rw [response,probeAt bigClosed]
    funext a; apply propext; change app3 big bot bot .ground ↔ True; simp only [app3,bigAp]; exact iff_of_true trivial trivial
  have a : response bot big = bot := by simp [response,apBot]
  rcases test h (four bigClosed bigClosed cb cb) n with e|e
  · exact ne (u.symm.trans (congrFun e .a))
  · exact ne ((congrFun e .b).symm.trans a)

end F17.BooleanPairing.Signal
