import FrontierResearch.FamilyPrices.Layer
import FrontierResearch.FamilyPrices.Bound

/-! If only corresponding levels may interact, a single token at a fixed height must distinguish as many different totals as the height allows. -/
namespace F17.FamilyPrices
open SwappedModels (add front next head tail)
open ExactResources (Web Slot Bag single Pred Value Env tag val raw table trace
  noneV nothing empty ap supply Cost fits fitsOne fitsEmpty provides provided present
  offer presented presentSupports oneSupply zeroSupply addSupply listRep)
open ExactResources.Cost
open MarkedObservations (member fitsMembers)
open PairedTraces (showBag vivid atOne listed)
open FamilyTraces (Terms Labels grid atEmpty atSingles)
variable {ι : Type} {V : Web} {w : ι → Web} {R : Type} [Cost R]
open scoped ChargedTests
variable {W : Web}

open MarkedObservations (Heads atom initialToken pair iterate named)
open FiniteSpecialisation.Relative (T)
variable {H K : Heads} {t : Ty} {e d : Tm} {f : H.w.D → H.w.D} {g : K.w.D → K.w.D}

noncomputable def pile (H : Heads) (t : Ty) (f : H.w.D → H.w.D)
    (x y : Nat → H.w.D) : Nat → H.w.D
  | 0 => initialToken H t
  | n+1 => f (step H (x n) (y n) (pile H t f x y n))

def total (V W : Web) (c : Tariff V W) (x y : Nat → V.D) (u v : Nat → W.D)
    (z : Int) : Nat → Int
  | 0 => z
  | n+1 => c (y n) (v n) - (c (x n) (u n) - total V W c x y u v z n)

theorem price (h : Embeds 0 (T t) t e d)
    (a : ∀ p, trace H.w e d p (f p)) (b : ∀ p, trace K.w e d p (g p))
    (c : Tariff H.w K.w) x y u v n σ r :
    read c t σ (pile K t g u v n) (pile H t f x y n) r ↔
      r = total H.w K.w c x y u v (c (atom H 0) (atom K 0)) n := by
  induction n generalizing r with
  | zero => exact start c h.target σ (by intro i l;omega) r
  | succ n ih =>
    rw [pile,pile,total]
    exact (compare h.code h.decode (a _) (fun _ : Unit => b _) (fixed c) σ r).symm.trans
      (nextAt c t _ _ _ σ ih _ _ _ _ r)

def mark (K : Heads) (i : Nat) (x : K.w.D) : Bool :=
  decide (K.name x ≠ 0 ∧ K.name x ≤ i ∧ K.name x % 2 = 0)

theorem tally (h : Embeds 0 (T t) t e d) (a : ∀ p, trace H.w e d p (f p))
    (b : ∀ p, trace K.w e d p (g p)) (i n : Nat) (σ r) :
    read (paint H.w K.w (mark K (2*i))) t σ (iterate K t g n) (iterate H t f n) r ↔
      r = (min i n : Nat) := by
  let c := paint H.w K.w (mark K (2*i))
  induction n generalizing r with
  | zero =>
    rw [iterate,iterate,start _ h.target _ (by intro j l;omega)]
    simp [paint,mark,named]
  | succ n ih =>
    rw [iterate,iterate]
    have u := (compare h.code h.decode (a (pair H n (iterate H t f n)))
      (p := fun _ : Unit => pair K n (iterate K t g n))
      (q := fun _ => g (pair K n (iterate K t g n))) (fun _ => b _) (fixed c) σ r).symm
    refine u.trans ((nextAt c t _ _ _ σ ih (atom H (2*n+1)) (atom H (2*n+2))
      (atom K (2*n+1)) (atom K (2*n+2)) r).trans ?_)
    simp only [c,paint,mark,named,decide_eq_true_eq]
    split <;> split <;> omega

end F17.FamilyPrices
