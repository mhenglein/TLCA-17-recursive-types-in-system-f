import FrontierResearch.BooleanPairing.Path
namespace F17.BooleanPairing.Signal
open Pure.Model Square F17.Stream Orbit
open F17.Positions (big bigClosed bigAp)
open Tags (bot cb ap apBot val closedAp)

def plus : Can := ⟨fun x => small.holds x ∨ x = red,.inl small.base⟩
def single := row probe bot bot bot
structure Branch (m : D → D) (l : Tm) : Prop where
  closed : ∀ {x}, Closed x → Closed (m x)
  typed : Has 0 [] l (.arr T T)
  recover : ∀ {x}, Closed x → ap (Raw.value l) (m x) = x
  respects : ∀ {b}, Fixed b → ∀ {x}, good x → H b T x → H b T (fun i => m (x i))

theorem firstBranch {p l r} (q : Pair 0 T p l r) : Branch (fun x => join p x bot) l :=
  ⟨fun h => good _ h cb,q.left,fun h => (exactPair q h cb).1,
    fun {_} k {_} g h => pairTest q k g (fun _ => cb) h absent⟩

theorem nextBranch {p l r} (q : Pair 0 T p l r) : Branch (join p bot) r :=
  ⟨fun h => good _ cb h,q.right,fun h => (exactPair q cb h).2,
    fun {_} k {_} g h => pairTest q k (fun _ => cb) g absent h⟩

theorem plusFixed : Fixed plus := by
  rintro x (h|rfl)
  · exact bases.1 _ h
  · exact bases.2.2.2 _ (.inr (.inl rfl))

theorem plusProbe : H plus T single := by
  intro n gn _
  apply ztest.mpr
  have u : response probe (n .a) = bot ∨ response probe (n .a) = big := by
    rw [response,probeAt (gn .a)]; exact detectCases _
  rcases u with h|h
  · exact Or.inl (Or.inl (ext h (by simp [observe,act,single,row,apBot,diag])
      (by simp [observe,act,single,row,apBot,diag]) (by simp [observe,act,single,row,apBot,diag])))
  · exact Or.inr (ext h (by simp [observe,act,single,row,apBot,red])
      (by simp [observe,act,single,row,apBot,red]) (by simp [observe,act,single,row,apBot,red]))

theorem liftN {n} (h : H small Church.N n) : H plus Church.N n := by
  apply numeral.mpr
  intro c w
  exact numeral.mp h c (fun _ e => w _ (.inl e))

def adapt (n : Row) (k : Nat) := row (n .a) (n .b) (partialN k) (partialN k)

theorem adaptN {n k} (h : Path n k false) : H mixed Church.N (adapt n k) := by
  apply numeral.mpr
  intro c w f u g z v _
  have a : run (adapt n k) f z .c = steps (f .c) k bot := partialRun k (u .c) (v .c)
  have b : run (adapt n k) f z .d = steps (f .d) k bot := partialRun k (u .d) (v .d)
  have d := h f z u v
  simp only [Bool.false_eq_true, ↓reduceIte] at d
  rcases d with ⟨s,t⟩|⟨s,t⟩
  · rw [show run (adapt n k) f z = walks f k (diag bot) from ext s t a b]
    exact keepWalk u (fun _ => cb) g c.base k
  · rw [show run (adapt n k) f z = walks f k signal from ext s t a b]
    exact keepWalk u (four bigClosed bigClosed cb cb) g (w signal (.inr (.inl rfl))) k

theorem genuine {n k} (h : Path n k true) : H dark Church.N (diag (n .a)) := by
  apply numeral.mpr
  intro c _ f u g z v a
  have eq : run (diag (n .a)) f z = walks f k z := by
    funext j
    have e := h (diag (f j)) (diag (z j)) (fun _ => u j) (fun _ => v j)
    simp only [↓reduceIte] at e
    exact e.1
  rw [eq]
  exact keepWalk u v g a k

theorem needed {tick} (ct : Closed tick) (un : Unique tick)
    {m l} (q : Branch m l) :
    ∃ k, response (m big) (partialN k) ≠ bot := by
  apply Classical.byContradiction
  intro bad
  have silence (k) : response (m big) (partialN k) = bot :=
    Classical.byContradiction (fun e => bad ⟨k,e⟩)
  have sg : good single := four probeGood cb cb cb
  have h : H small T (fun j => m (single j)) := by
    intro n gn hn
    apply ztest.mpr
    rcases test (q.respects plusFixed sg plusProbe) gn (liftN hn) with ok|e
    · exact ok
    exfalso
    have live : response (m probe) (n .a) = big := congrFun e .a
    have quiet : response (m bot) (n .b) = bot := congrFun e .b
    obtain ⟨k,b,d⟩ := path ct un hn
    cases b with
    | true =>
      have a : H dark T single := darkProbe (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl)
      have z : seen (fun j => m (single j)) (diag (n .a)) = diag bot :=
        test (q.respects bases.2.2.1 sg a) (fun _ => gn .a) (genuine d)
      exact ne (live.symm.trans (congrFun z .a))
    | false =>
      have z := test (q.respects bases.2.1 (four probeGood cb bigClosed cb) mixedProbe)
        (four (gn .a) (gn .b) (goodPartial k) (goodPartial k)) (adaptN d)
      rcases z with e|e|e|e
      · exact ne (live.symm.trans (congrFun e .a))
      · exact ne ((congrFun e .b).symm.trans quiet)
      · exact ne ((congrFun e .c).symm.trans (silence k))
      · exact ne (live.symm.trans (congrFun e .a))
  have f := term q.typed bases.1 _ (fun j => q.closed (sg j)) h
  have eq : act (diag (Raw.value l)) (fun j => m (single j)) = single :=
    funext fun j => q.recover (sg j)
  rw [eq] at f
  exact noProbe f

end F17.BooleanPairing.Signal
