import FrontierResearch.SharedIteration.Towers
import FrontierResearch.BooleanPairing.Head.Law

/-! The two probes of #67 at the different carrier of #68.
The iterator can use its child at A only. The full map must work at both probes. -/
namespace F17.FiniteSpecialisation.Binary.Guard
open Pure.Model Diagonal ProperSubtree Tm
open Tags (ap bot cb cp closedAp eval initial tiny)
open FiniteSelectors (policy spine scope)
open BooleanPairing.Head (pulse closedPulse miss lit left right different watch watched)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem ok : Ty.ok 0 N := unsafeCarrier.1

def V (w : Pure.Model.D) : Policy := fun t q =>
  policy [2] t q ∧ (t = N → q.holds w ∨ q.holds (pulse left) ∨ q.holds (pulse right))

theorem available {i} (ne : i ≠ FiniteSelectors.sel 2) (nt : i ≠ N) (w q) : V w i q :=
  ⟨FiniteSelectors.outside (by simpa [FiniteSelectors.free] using ne) _,fun h => False.elim (nt h)⟩

theorem dark {i w x} (o : Ty.ok 0 i) (h : V w i tiny)
    (p : holds (V w) N initial x) : ¬ lit i x := by
  have e : ap (ap x (code i)) bot = bot := p i o tiny h bot cb (basic _ _ _)
  rw [lit,e]
  exact fun a => a

theorem separates (w) : watch.separates (V w) N w := by
  intro q h j _ z g
  rcases h.2 rfl with v|v|v
  · exact v
  · exact False.elim (dark (i := left) (FiniteSelectors.shape 0).1 (available (by decide) (by decide) _ _)
      (g _ (closedPulse _) v) z.1)
  · exact False.elim (dark (i := right) (FiniteSelectors.shape 1).1 (available (by decide) (by decide) _ _)
      (g _ (closedPulse _) v) z.2)

theorem freeN : FiniteSelectors.free [2] N := by
  simp only [FiniteSelectors.free,List.mem_singleton]
  rintro _ rfl
  decide

theorem atN (w) (q : Tags.Can) (p : q.holds w ∨ q.holds (pulse left) ∨ q.holds (pulse right)) :
    V w N q := ⟨FiniteSelectors.outside freeN _,fun _ => p⟩

theorem sameSpine (w s σ x) :
    holds (policy [2]) (spine s) σ x ↔ holds (V w) (spine s) σ x := by
  induction s generalizing x with
  | zero => exact Iff.rfl
  | succ s ih => simp only [spine,holds,ih]

theorem sameSelector (w s x) :
    (FiniteSelectors.Q [2] s).holds x ↔ holds (V w) (FiniteSelectors.sel s) initial x := by
  rw [FiniteSelectors.original]
  constructor
  · intro p t o q h
    exact (sameSpine w s _ _).mp (p t o q h.1)
  intro p t o q h
  apply (sameSpine w s _ _).mpr
  by_cases e : t = N
  · subst t
    exact meet different ((FiniteSelectors.shape s).2.2 false |>.1 rfl)
      (p N o _ (atN w (extra q (pulse left)) (.inr (.inl (.inr rfl)))))
      (p N o _ (atN w (extra q (pulse right)) (.inr (.inr (.inr rfl)))))
  exact p t o q ⟨h,fun y => False.elim (e y)⟩

theorem coverage : covers (scope [2]) true N := by
  simp [N,H,Q,L,K,F,R,bit,sel,a,Ty.liftAt,covers,Ty.ok,scope]
  <;> rfl

theorem complete {w} (p : holds (V w) N initial w) : accepts (V w) (V w) := by
  intro τ σ l h a
  have y : agrees (policy [2]) τ σ := fun j => (h j).1
  obtain ⟨z,b⟩ := FiniteSelectors.repair (sameSelector w)
  refine ⟨z l y a,?_⟩
  by_cases v : ∃ i, a = Ty.var i
  · obtain ⟨i,rfl⟩ := v
    simpa [fill,interp,holds] using (h i).2
  intro u
  exact .inl (patternPasses b l y v u coverage p ok)

theorem excludes {c r f} (p : holds (V (start N c)) N initial (start N c))
    (z : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r := by
  have a : ∀ q, V (start N c) (other N) q :=
    available (by decide) (differs N).2 _
  exact watch.criterion ok (a _) p (ProperSubtree.typed (complete p) (a Tags.tiny) z) watched (separates _)

-- The map supplied to the iterator step, under k, l, g, f, h, p.
def view := lam N (app (var 3) (app (inst (var 0) (.var 1)) (var 5)))

theorem oneView {ξ ρ : Env} {A} (e : ξ 1 = code A)
    {x} (c : Closed x) (d : ap x (code A) = bot) :
    ap (val view ξ ρ) x = ap (ρ 2) bot := by
  rw [view,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) c]
  simp only [val,tag,push,e,d,Tags.apBot]

theorem field {w σ k} (hk : holds (V w) (K a) σ k) (ξ ρ : Env)
    (t : Valid ξ) (r : Valid ρ) {A} (e : ξ 1 = code A)
    (g : (σ 0).holds (ap (ρ 2) bot)) :
    (σ 0).holds (ap (ap (ap k (code N)) (val view ξ ρ)) bot) := by
  have one (i) (v : i = left ∨ i = right) (d : A ≠ i) :
      (σ 0).holds (ap (ap (ap k (code N)) (val view ξ ρ)) bot) := by
    let q := extra tiny (pulse i)
    have b : V w N q := by
      apply atN
      rcases v with rfl|rfl
      · exact .inr (.inl (.inr rfl))
      · exact .inr (.inr (.inr rfl))
    refine hk N ok q b _ (closedVal view t r) ?_ bot cb (basic _ _ _)
    intro x cx p
    have out : ap x (code A) = bot := by
      change x = bot ∨ x = pulse i at p
      rcases p with rfl|rfl
      · exact Tags.apBot _
      · exact miss d
    rw [oneView e cx out]
    exact g
  by_cases h : A = left
  · exact one right (.inr rfl) (by rw [h]; decide)
  exact one left (.inl rfl) h

theorem passes (w) : holds (V w) N initial (start N make) := by
  unfold make
  rw [BooleanPairing.Unsafe.startLam]
  intro A o P _ h ch ph
  have ca : Closed (code A) := cp _
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) ca,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ch,val,val]
  have vr := (F17.Stream.Raw.valid.pushD cb).pushD ch
  have vt := (valid (base N)).pushD ca
  refine ph _ (closedVal _ vt vr) ?_
  intro X ox S _ f cf pf g cg pg l cl pl
  have cx : Closed (code X) := cp _
  unfold pack
  rw [val,eval (finVal _ (Tags.change _) (Tags.fixed _)) cx,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cf,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cg,
    val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cl,val,val]
  let ξ := push (code X) (push (code A) (coded (base N)))
  let ρ := push l (push g (push f (push h (push bot F17.Stream.Raw.empty))))
  have vρ : Valid ρ := ((vr.pushD cf).pushD cg).pushD cl
  have vξ : Valid ξ := vt.pushD cx
  refine pf _ (closedVal _ vξ vρ) ?_
  rw [val,val,val]
  refine pl _ (closedVal _ vξ vρ) ?_ _ (closedVal _ vξ vρ) ?_
  · intro b cb' _
    rw [keep,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) cb']
    simp only [val,ρ,push,Tags.apBot]
    exact S.base
  intro k ck pk
  rw [iterateField,val,eval (finVal _ (Tags.fixed _) (Tags.change _)) ck]
  have eq : tag N ξ = code N := by
    unfold ξ
    rw [envEq,envEq]
    have l : legal (extend X (extend A (base N))) := by
      rintro (_|_|i)
      · exact ox
      · exact o
      · exact legalBase N i
    rw [packed l,literal ok]
  change S.holds (ap (ap (ap k (tag N ξ)) (val view ξ (push k ρ))) bot)
  rw [eq]
  exact field pk ξ (push k ρ) vξ (vρ.pushD ck) (A := A) rfl (pg bot cb P.base)

theorem noRule {r f} (hr : Has 0 [] r (Interaction.recursion N f)) :
    ¬ Algebra.Law N make r := excludes (passes _) hr

/-- The constructor need only agree on the semantic bottom argument. -/
theorem sameStart {c r f} (e : start N c = start N make)
    (hr : Has 0 [] r (Interaction.recursion N f)) : ¬ Algebra.Law N c r := by
  apply excludes _ hr
  rw [e]
  exact passes _

open F17.Stream in
theorem noFull {r} (hr : Has 0 [] r (.all (BooleanPairing.body N))) :
    ¬ BooleanPairing.law N make r := by
  intro law
  apply noRule (f := BooleanPairing.F (.var 0)) hr
  have hc := reader.code
  simpa only [Algebra.Law,Algebra.foldAt,Algebra.under,BooleanPairing.law,BooleanPairing.call,
    (typeFree hr).1,(typeFree hc).1,still hc,still hr] using law

/-- A closed term of the required type. Its iterator step follows the first child. -/
def follow := gen (lam (.arr a (.var 1)) (lam (F a)
    (app (var 1) (app (var 0) (BooleanPairing.bit 1)))))
def control := gen (lam (BooleanPairing.alg N a) (lam N
    (app (app (inst runI a) follow) (var 0))))

theorem typed : Has 0 [] control (.all (BooleanPairing.body N)) := Check.sound rfl

theorem separation :
    Embeds 0 (BooleanPairing.F N) N make decode ∧
    BooleanPairing.Pair 0 N (BooleanPairing.pack N make)
      (BooleanPairing.proj N decode 1) (BooleanPairing.proj N decode 0) ∧
    Has 0 [] runI (.all (.arr (K a) (.arr N a))) ∧
    Has 1 [F N,K a] lhs a ∧ Has 1 [F N,K a] rhs a ∧ Conv lhs rhs ∧
    Has 0 [] control (.all (BooleanPairing.body N)) ∧
    ∀ r, Has 0 [] r (.all (BooleanPairing.body N)) → ¬ BooleanPairing.law N make r :=
  ⟨reader,shared,types.2.2,openTypes.1,openTypes.2,iterateLaw,typed,fun _ => noFull⟩

end F17.FiniteSpecialisation.Binary.Guard
