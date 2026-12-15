# Number each recorded pass

This replaces the proof starting from `Tree` in [AllPasses](../cert/AllPasses.md). The predicates up to `AtChild` are unchanged. The induction uses `FirstPass.Recorded` and takes the child from the same `deck` at the given slot. [How to test](README.md).

````lean
import Forest
open F17 FirstPass

namespace Cut17.Numbered
set_option maxHeartbeats 1800000

def Early {v} (a : D v) (j : Nat) :=
  ∀ p q, Side p (Old j) (Earlier j (fun _ _ _ => True)) a q

theorem reset {v} {a : D v} {j p q R}
    (h : Side p (Old j) (Earlier j R) a q) : Early a j := by
  induction a generalizing q with
  | ref => exact fun _ _ => ⟨h.1,trivial⟩
  | code env ih =>
    intro _ _
    exact ⟨fun i y e => h.1 i y e,fun i => ih i (h.2 i) _ _⟩
  | gate g _ _ ih => exact fun _ _ => ih h _ _

/-- Every node retains a single run before a colouring is chosen.
    Each individual comparison extends the incoming colours once,
    simultaneously for all selected children. -/
def DataAt (t d : Ty) (s a : Env) (i j n m : Nat) (past : List Event)
    {v} (seed : D v) (hist : List Event) {l} (deck : Deck l) (occ : Nat) :=
  ∀ p q R, Coloured t past 0 p → Side p (Old j) (Earlier j R) seed q →
    ∃ ink, Retain n m p ink ∧ Coloured t hist 0 ink ∧ Since ink past hist ∧
    let c := change ink past hist
    R i occ (q ^^ c) ∧
    (∃ z, Transfers ink c d j a l z ∧ (flips ink z ^^ flips ink (tip s j d)) = c) ∧
    ∀ {u b g w x} {label : D x}, Pick (showEnv a) d (drop l) u b g w →
      Selected deck u label → Track (Born t hist) label ∧
      Side ink (Old (j+width d)) (Earlier (j+width d) (Expect (j+u) q)) label (q ^^ c)

mutual
inductive Passes (t : Ty) : Ty → Env → Env → {v : V} → Nat → Nat → Nat →
    Nat → List Event → D v → Prop where
  | head {d s a v i j n m past l occ k h hist} {seed : D v} {deck : Deck l} :
      Forest t n m past → Track (Born t past) seed → Early seed j →
      Safe s → Safe a → Atomic s → Atomic a → i < j →
      W v (at0 s d) →
      Run (z:=.ref i (at0 a d)) n m past k h hist seed (entry s j d) (.ref occ) deck →
      Fit (at0 a d) l → Shape d j (drop l) → Forest t k h hist →
      DataAt t d s a i j n m past seed hist deck occ →
      (∀ u b g w, Pick (showEnv a) d (drop l) u b g w →
        AtChild t b (through a l u) (through s (enter s j d) u) (j+u) (j+width d) k h hist deck u) →
      Passes t d s a i j n m past seed

inductive AtChild (t : Ty) : Ty → Env → Env → Nat → Nat → Nat → Nat → List Event →
    {l : Fs} → Deck l → Nat → Prop where
  | atSlot {d s a i j k h hist l u x} {deck : Deck l} {label : D x} :
      Selected deck u label → Passes t d s a i j k h hist label →
      AtChild t d s a i j k h hist deck u
end

/-- Number each recorded execution exactly once. Its output deck fixes
    every child before any of the colour comparisons is requested. -/
theorem recordedPasses {t d s a v i j n m past} {seed : D v}
    (tree : Recorded d s a v i j n) (lt : i < j)
    (f : Forest t n m past) (alive : Track (Born t past) seed) (fresh : Early seed j)
    (fuel : Nat) (bound : sizeOf d < fuel) : Passes t d s a i j n m past seed := by
  induction fuel generalizing d s a v i j n m past with
  | zero => omega
  | succ fuel ih =>
    cases tree with
    | @head _ _ _ _ _ _ _ k l ss as' st at' _ w exec ft sh kids =>
      obtain ⟨h,hist,head,deck,num⟩ := liftRun exec m past seed (entry s j d)
      cases head with
      | ref occ =>
        obtain ⟨fo,_,stack⟩ := runForest num f alive entering
        have data : DataAt t d s a i j n m past seed hist deck occ :=
          fun _ _ _ col side => (paintedPass ss st w lt num ft sh f alive col side).2
        refine .head f alive fresh ss st as' at' lt w num ft sh fo data ?_
        let zero : Ink := ⟨fun _ => false,fun _ => false⟩
        obtain ⟨_,_,_,_,_,_,sub⟩ := data zero false _ (fun _ _ _ _ _ _ => rfl) (fresh _ _)
        intro u c g y pick
        have small := R2Head.smaller pick
        have wid := (pickAgain pick base).1
        cases kids u c g y pick with
        | @found _ _ _ _ _ _ _ _ _ _ x A B atK _ _ fromA fromS child =>
          subst A
          subst B
          obtain ⟨label,sel⟩ := choose deck atK
          exact .atSlot sel (ih (seed:=label) child (by omega) fo (selection stack sel)
            (reset (sub pick sel).2) (by omega))

theorem fromRecorded {u v : Ty} {e d : Tm} (o : v.ok 0)
    (trace : Recorded u base base (root u v e d) 0 1 0) :
    Passes v u base base 0 1 0 1 [] (start u v e d) :=
  recordedPasses trace (Nat.zero_lt_succ _)
    (.base o) (originSeed u v e d) (reset (initial (p:=⟨fun _ => false,fun _ => false⟩) u v e d))
    (sizeOf u + 1) (Nat.lt_succ_self _)

theorem allPasses {u v : Ty} {e d : Tm} (o : v.ok 0) (he : Has 0 [] e (.arr u v))
    (hd : Has 0 [] d (.arr v u)) (raw : Conv (.app d (.app e (.var 0))) (.var 0)) :
    Passes v u base base 0 1 0 1 [] (start u v e d) :=
  fromRecorded o (R2Head.fromRaw he hd raw)

#print axioms fromRecorded
#print axioms allPasses
end Cut17.Numbered
````
