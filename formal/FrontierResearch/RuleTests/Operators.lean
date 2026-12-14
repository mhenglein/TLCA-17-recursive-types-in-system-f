import FrontierResearch.RuleTests.Control

/-! A fixed increasing sequence of graph functions suffices, even if
every finite approximation must pass at every state. -/
namespace F17.RuleTests.Operators
open Pure.Model Diagonal
open Tags (ap initial cb closedAp eval constFin)
open Height (sub chain chainClosed)
open CarrierAmplification (menu free wide closedRequest)
open FiniteSpecialisation.Relative (T)

abbrev Op := SetD → SetD → SetD
def mono (A : Op) := ∀ N E L P, allOf N L → allOf E P → allOf (A N E) (A L P)
def lfp (A : Op) (P : SetD) (s : D) := ∀ L, allOf (A L P) L → L s
def loop (s : D) (N E : SetD) := N = (· = s) ∧ E = (fun _ => False)
def table (A : Op) : Table := fun s N E => loop s N E ∨ A N E s
def stage (n c b i) := chain (source (raw n c) b) i
def union (f : Nat → D) : D := fun t => ∃ i, f i t

variable {A : Op} {W : Policy} {n b : Ty} {c r : Tm} {P L : SetD}

theorem stableIff (m : mono A) : stable (table A) P L ↔ allOf (A L P) L := by
  constructor
  · intro h s d u
    exact h s d ⟨L,P,.inr u,fun _ _ k => k,fun _ _ k => k⟩
  rintro h s d ⟨N,E,⟨rfl,_⟩|k,v,g⟩
  · exact v _ d rfl
  · exact h _ d (m _ _ _ _ v g _ d k)

theorem isLeast (m : mono A) (P s) : least (table A) P s ↔ lfp A P s :=
  ⟨fun u _ t => u _ ((stableIff m).mpr t),fun u _ t => u _ ((stableIff m).mp t)⟩

theorem stageClosed (n c b i) : Closed (stage n c b i) :=
  chainClosed (sourceClosed (closedRaw _ _) _) _

theorem stageStep (n c b i) {s} (h : Closed s) :
    ap (stage n c b (i+1)) s = ap (raw n c) (payload b (stage n c b i) s) := by
  change ap (Height.next (source (raw n c) b) (stage n c b i)) s = _
  rw [Height.next,source,eval (updateFin _ _) (Height.constClosed (stageClosed _ _ _ _)),
    unwrap,Height.constP,eval (constFin _) cb,eval (constFin _) cb,update,
    eval (bodyFin _ _ _) h]
  rfl

theorem passes (o : b.ok 0) (m : encodes W b (table A)) (u : ∀ q, W vv q)
    (hc : holds W (.arr (T n) n) initial (raw n c)) (i) {s} (h : Closed s) :
    carrier W n (ap (stage n c b i) s) := by
  induction i with
  | zero =>
    rw [stage,chain,Tags.apBot]
    exact basic _ _ _
  | succ i ih =>
    rw [stageStep _ _ _ _ h]
    apply hc _ (show Closed (payload b (stage n c b i) s) from closedRequest _ _ _)
    apply (shape o m u (stageClosed _ _ _ _) h _ _).mpr
    refine ⟨(· = s),fun _ => False,.inl ⟨rfl,rfl⟩,?_,fun _ _ z => False.elim z⟩
    rintro _ _ rfl
    exact ih

theorem increasing (n c b s i) : sub (ap (stage n c b i) s) (ap (stage n c b (i+1)) s) := by
  rintro a ⟨us,e,g⟩
  exact ⟨us,Height.inc _ _ _ e,g⟩

theorem limit (n c b s) : ap (states n c b) s = union (fun i => ap (stage n c b i) s) := by
  funext t
  apply propext
  constructor
  · rintro ⟨us,⟨i,g⟩,h⟩
    exact ⟨i,us,g,h⟩
  rintro ⟨i,us,g,h⟩
  exact ⟨us,⟨i,g⟩,h⟩

/-- No chosen graph depends on A. The external set P used to evaluate
A is the interpretation of N in the policy for A. -/
theorem universal (p : Programs n c r) :
    ∃ b, wide c r b ∧ b ≠ other n ∧ b ≠ n ∧
      Closed (states n c b) ∧ Closed (recover n r) ∧ (∀ i, Closed (stage n c b i)) ∧
      ∀ s, Closed s →
        ap (recover n r) (ap (states n c b) s) = s ∧
        (∀ i, sub (ap (stage n c b i) s) (ap (stage n c b (i+1)) s)) ∧
        ap (states n c b) s = union (fun i => ap (stage n c b i) s) ∧
        ∀ A, mono A →
          let J := carrier (policy b (table A)) n
          (∀ i, J (ap (stage n c b i) s)) ∧ (J (ap (states n c b) s) ↔ lfp A J s) := by
  obtain ⟨b,w,d,k,z,g,y,h⟩ := RuleTests.universal p
  refine ⟨b,w,d,k,z,g,stageClosed _ _ _,?_⟩
  intro s cs
  refine ⟨y _ cs,increasing _ _ _ _,limit _ _ _ _,?_⟩
  intro A m
  have a := allows w (table A)
  have t := PredicateChoices.term n a (atOther d _) (fun _ f => f.2.2.1) p.ctor
  exact ⟨fun i => passes w.1 (codes _ _) (free a) t i cs,
    (h _ _ cs).trans (isLeast m _ _)⟩

def constant (K : SetD) : Op := fun _ _ => K
theorem constantMono (K) : mono (constant K) := fun _ _ _ _ _ _ _ _ h => h

/-- Read out any subset by varying only the menu at b. -/
theorem arbitrary (p : Programs n c r) :
    ∃ b, wide c r b ∧ ∀ K : SetD,
      let J := carrier (policy b (table (constant K))) n
      ∀ s, Closed s →
        (∀ i, J (ap (stage n c b i) s)) ∧ (J (ap (states n c b) s) ↔ K s) := by
  obtain ⟨b,w,_,_,_,_,_,g⟩ := universal p
  refine ⟨b,w,?_⟩
  intro K J s h
  obtain ⟨q,v⟩ := (g s h).2.2.2 _ (constantMono K)
  refine ⟨q,v.trans ?_⟩
  exact ⟨fun d => d K (fun _ _ a => a),fun t _ e => e s h t⟩

end F17.RuleTests.Operators
