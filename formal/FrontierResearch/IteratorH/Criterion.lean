import FrontierResearch.IteratorH.Base

namespace F17.Layered.IteratorH
open Pure.Model
open PairLaw
open Tags (Can Assignment codes ap bot cb cp closedAp closedAbs constFin eval absD)
open Tags.Boundary (finId)
open Diagonal (base other differs code key)
open Stream.Raw (empty)
open FiniteSpecialisation (a)
open FiniteSpecialisation.Joint
open Paired (pair report mark)
open Cofinal (total)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def marked := Paired.mark (large a) 0

def probe (w : D) (j : Nat) :=
  absD fun x => absD fun y =>
    fun z => x (Tags.token (j+1)) ∧ y (key marked) ∧ Paired.report w z

theorem probeOne (w : D) (j : Nat) :
    Tags.Fin (fun x => absD (fun y =>
      fun z => x (Tags.token (j+1)) ∧ y (key marked) ∧ Paired.report w z)) := by
  intro x z h
  obtain ⟨l,r,f⟩ := finId x _ h.1
  exact ⟨l,r,fun y p => ⟨f y p,h.2⟩⟩

theorem probeTwo (w : D) (j : Nat) (x : D) :
    Tags.Fin (fun y =>
      fun z => x (Tags.token (j+1)) ∧ y (key marked) ∧ Paired.report w z) := by
  intro y z h
  obtain ⟨l,r,f⟩ := finId y _ h.2.1
  exact ⟨l,r,fun v p => ⟨h.1,f v p,h.2.2⟩⟩

theorem probeClosed {w} (hw : Closed w) (j) : Closed (probe w j) :=
  closedAbs (probeOne _ _) (fun _ _ =>
    closedAbs (probeTwo _ _ _) (fun _ _ _ _ e h =>
      ⟨h.1,h.2.1,Paired.reportClosed hw e h.2.2⟩))

theorem picks (w j i t) :
    run (probe w j) (Tags.codes.get i) (Diagonal.code t) =
      if i = j+2 ∧ t = marked then Paired.report w else Tags.bot := by
  rw [run,probe,eval (probeOne w j) (Tags.codes.valid i),
    eval (probeTwo w j _) (show Closed (Diagonal.code t) from Tags.cp _)]
  funext z
  split
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    exact propext ⟨fun p => p.2.2,fun v => ⟨Ent.refl,Ent.refl,v⟩⟩
  · next h =>
    exact propext ⟨fun v => False.elim (h ⟨Tags.privateToken v.1,(Diagonal.hit _ _).mp v.2.1⟩),
      fun e => False.elim e⟩

def policy (w : D) (c : Tm) : PairLaw.Policy := fun t i d e q =>
  PairLaw.Eventually d e ∧
    (i = 0 ∨ ∃ j, i = j+2 ∧ t = marked ∧ d = Tags.tiny ∧ e = special j ∧
      ∀ x, x ≠ w → q.holds Tags.bot (Paired.pair w x)) ∧
    (t = M →
      (d.holds (lowInput c) ∧ (∀ r, (e r).holds (lowInput c)) ∧
        q.holds (lowInput c) (input M c)) ∨
      ∃ j, q.holds Tags.bot (probe w j))

def Member (w : D) (c : Tm) :=
  PairLaw.holds (policy w c) M initial seed init (lowInput c) (input M c)

theorem free (w : D) (c : Tm) (q : Binary) :
    policy w c (Diagonal.other M) 0 (name a) (uniform (name a)) q := by
  refine ⟨⟨0,fun _ _ => rfl⟩,.inl rfl,?_⟩
  intro e
  exact False.elim ((Diagonal.differs M).2 e)

theorem rigidM : Diagonal.rigid M := by
  apply Diagonal.unique
  simp only [LimitChoices.Iteration.M, LimitChoices.Iteration.alg,
    FiniteSpecialisation.Relative.a, FiniteSpecialisation.Relative.b,
    PredicateChoices.F, PredicateChoices.step, Ty.liftAt, Nat.lt_irrefl,
    ↓reduceIte, Nat.zero_add, Nat.not_lt_zero, Nat.reduceAdd,
    PredicateChoices.B, P, Diagonal.bare, Ty.ok, Nat.lt_add_one,
    and_false, Nat.zero_lt_succ, and_self, Nat.reduceLT,
    not_false_eq_true, and_true, Nat.lt_one_iff, reduceCtorEq]

theorem privateCase (w c j) :
    policy w c marked (j+2) Tags.tiny (special j) (upper Paired.apart) := by
  refine ⟨⟨row j + 1,fun r hr => if_neg (Nat.ne_of_gt (show row j < r from by omega))⟩,
    .inr ⟨j,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · exact fun _ ne => Paired.accepted.mpr ne
  · intro e
    contradiction

theorem outside {w c j x} (hw : Closed w)
    (h : ∀ A π, low K (add A π) w) :
    ¬ PairLaw.holds (policy w c) M initial seed init x (probe w j) := by
  intro z
  have bad := z _ (stampOk _) _ _ _ _ (privateCase w c j)
    _ hw (h _ _) (fun _ => h _ _) bot cb
    (by intro T ot i p e r d f cf pf ef g cg fg x cx px ex y cy xy
        simp only [run,Tags.apBot]
        exact Paired.apart.base)
  rw [picks,if_pos ⟨rfl,rfl⟩,Paired.reportAt hw cb] at bad
  exact Paired.accepted.mp bad rfl

theorem readyAt {w c t} (hc : Has 0 [] c (.arr t M)) (p : Member w c) :
    PairLaw.ready (policy w c) := by
  intro τ σ π δ l ev t u
  obtain ⟨i,h⟩ := ev
  refine ⟨⟨i,?_⟩,.inl rfl,?_⟩
  · intro r b
    rw [interp,h r b]
  intro eq
  have et := rigidM t ⟨u,τ,l,eq⟩
  subst t
  exact .inl ⟨lowerInput hc,fun _ => lowerInput hc,p⟩

theorem criterion {c r f t w} (hw : Closed w)
    (h : ∀ A π, low K (add A π) w)
    (hc : Has 0 [] c (.arr t M))
    (hr : Has 0 [] r (Interaction.recursion M f))
    (p : Member w c) : ¬ Algebra.Law M c r := by
  intro law
  have initialOK : PairLaw.choices (policy w c) (base M) empty initial seed init :=
    fun _ => ⟨0,rfl,free w c _⟩
  have rgood : PairLaw.holds (policy w c) (Interaction.recursion M f)
      initial seed init (lowerRaw r) (raw M r) :=
    PairLaw.typing (fun h => h.1) (readyAt hc p) hr (Diagonal.legalBase _) initialOK
      ⟨0,fun _ _ => rfl⟩ ce ⟨start,fun _ => start⟩ (by intro i a h; simp at h)
  have xl := lowerInput hc
  have bad : (answer M r).holds
      (run (call M r) (lowInput c) (input M c)) := by
    refine rgood (other M) (differs _).1 0 _ _ _ (free w c (upper (answer M r)))
      bot cb (Tags.basic _ _ _ _) (fun _ => Tags.basic _ _ _ _) step cs ?_
      (lowInput c) (closedAp (cl c) _) ?_ ?_ (input M c)
      (closedAp (closedAp (cr M c) _) _) ?_
    rotate_left
    · unfold low; rw [Tags.weaken]; exact xl
    · intro r
      unfold PairLaw.more PairLaw.insert low
      rw [Tags.weaken]
      exact xl
    · rw [PairLaw.weaken]; exact p
    intro t ht i d e q hp b cb' _ _ j cj jgood v cv _ _ u cu ugood x cx _ _ z cz _
    rw [invoke (codes.valid i) (show Closed (code t) from cp _) cb' cj cv cu cx cz]
    intro eq
    obtain ⟨et,ej,eu,_⟩ := ExactStep.fields eq
    have en : t = M := (Diagonal.hit t M).mp (et.symm ▸
      (show code M (Diagonal.key M) from Ent.refl))
    subst t j u
    rcases hp.2.2 rfl with ⟨ed,ee,pass⟩ | ⟨k,probe⟩
    · exact ugood _ (closedAp (cl c) _) ed ee
        _ (closedAp (closedAp (cr M c) _) _) pass (equation (LimitChoices.Iteration.ok) law)
    · have fail := jgood bot cb d.base (fun i => (e i).base)
        _ (probeClosed hw k) probe
      rw [PairLaw.weaken,PairLaw.weaken,idAt cb (probeClosed hw k)] at fail
      exact (outside hw h) fail
  exact bad (equation LimitChoices.Iteration.ok law)

end F17.Layered.IteratorH
