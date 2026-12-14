import FrontierResearch.PredicateChoices.Query

/-! The alternative with iteration uses no recovery and no first map.
The split alternative uses no recursor. -/
namespace F17.PredicateChoices
open Pure.Model Diagonal
open Tags (ap initial closedAp)
open ArbitraryCarrier (iterLaw iterator iterCut recCut)
open FiniteSpecialisation.Relative (a)

def solves (m : Nat) (n : Ty) (c r : Tm) :=
  (Has 0 [] r (Interaction.recursion n (F m a)) ∧ Algebra.Law n c r) ∨
  (Has 0 [] r (iterator n (F m a)) ∧ iterLaw n c r) ∨
  Embeds 0 (F m n) n c r

def encoded (n c d m z) := ap (raw n c) (query d m z)
theorem encodedGood (n c d m z) : Closed (encoded n c d m z) := closedAp (closedRaw _ _) _
theorem encodedFin (n c d m) {f} (a : Tags.Fin f) :
    Tags.Fin (fun x => encoded n c d m (f x)) := Tags.finAp (Tags.constFin _) (queryFin d m a)

variable {m d : Nat} {n : Ty} {c r : Tm} {W : Policy} {K : Matrix}

theorem term (n : Ty) (a : CarrierAmplification.menu W c r)
    (u : ∀ q, W (other n) q) {s t}
    (w : ∀ i, CarrierAmplification.wide c r i → Probes.limit s < Probes.width i)
    (typed : Has 0 [] s t) : holds W t initial (raw n s) := by
  have g : permits W (fun i _ => Probes.limit s < Probes.width i) := by
    intro i body τ σ f l h ne k
    apply k _ (filledClosed l i _) _
    by_cases v : ∃ j, i = .var j
    · obtain ⟨j,rfl⟩ := v
      exact h j
    apply a
    intro y
    have eq := y.2.1 _ ⟨v,τ,l,rfl⟩
    exact ne (eq.symm ▸ w _ y)
  exact typing g typed (CarrierAmplification.thin s 0 []) (legalBase n)
    (fun _ => u _) Stream.Raw.valid (by intro i t ht; simp at ht)

theorem inverse (h : Embeds 0 (F m n) n c r) {x} (hx : Closed x) :
    ap (raw n r) (ap (raw n c) x) = x := by
  have lift (s t) (p : Has 0 [] s t) :
      val s (coded (base n)) (push x Stream.Raw.empty) = raw n s := by
    have k := upTm s 0 x (coded (base n)) Stream.Raw.empty
    rw [Stream.still p,insert_zero] at k
    exact k
  have eq := sound h.left (valid (base n)) (Stream.Raw.valid.pushD hx)
  rw [val,val,val,lift _ _ h.decode,lift _ _ h.code] at eq
  exact eq

theorem transfer (o : n.ok 0) (hc : Has 0 [] c (.arr (F m n) n)) (t : solves m n c r)
    (l : CarrierAmplification.menu W c r) (a : ∀ q, W (other n) q)
    (w : exactLabels W d K) (z : Value) :
    MenuDiagonal.J W n (encoded n c d m z.1) ↔ demand K m z := by
  have u := CarrierAmplification.free l
  have g := queryGood d m z.1
  constructor
  · intro b
    have v : ArbitraryCarrier.carrier W n (encoded n c d m z.1) := ⟨encodedGood _ _ _ _ _,b⟩
    rcases t with ⟨hr,t⟩ | ⟨hr,t⟩ | h
    · have f := term n l a (fun _ h => h.2.2.2) hr
      obtain ⟨q,p,_⟩ := recCut o t f (a _) g v
      exact (universal w u m _ z _).mp p.shape
    · have f := term n l a (fun _ h => h.2.2.2) hr
      obtain ⟨q,p⟩ := iterCut o t f (a _) g v
      exact (universal w u m _ z _).mp p.shape
    have f := term n l a (fun _ k => k.2.2.2) h.decode _ v.1 v.2
    unfold encoded at f
    rw [inverse h g] at f
    exact (universal w u m _ z _).mp f
  intro b
  exact term n l a (fun _ h => h.2.2.1) hc _ g ((universal w u m _ z _).mpr b)

end F17.PredicateChoices
