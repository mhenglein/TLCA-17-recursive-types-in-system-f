# Force two demands of one captured gate under a true open retraction

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Trial

namespace Colour117.Copied
open F17 FirstPass Cut17.Numbered

def U := Ty.all (.arr (.var 0) (.var 0))
def K0 := Ty.arr U (.var 0)
def V0 := Ty.all (.arr K0 (.var 0))
def enc := Tm.lam U (.gen (.lam K0 (.app (.var 0) (.var 1))))
def identity := Tm.lam U (.var 0)
def call (g k : Tm) := Tm.app (.inst g U) k
def dec := Tm.lam V0 (call (.var 0) (.lam U (call (.var 1) identity)))

theorem scopedU : U.ok 0 := by simp [U,Ty.ok]
theorem scopedV : V0.ok 0 := by simp [V0,K0,U,Ty.ok]
theorem encode : Has 0 [] enc (.arr U V0) :=
  .lam scopedU (.gen (.lam (by simp [K0,U,Ty.ok]) (.app (.var rfl) (.var rfl))))

theorem callType {Γ g k} (p : Has 0 Γ g V0) (q : Has 0 Γ k (.arr U U)) :
    Has 0 Γ (call g k) U :=
  .app (.inst (b:=.arr K0 (.var 0)) p scopedU) q

theorem decode : Has 0 [] dec (.arr V0 U) :=
  .lam scopedV (callType (.var rfl) (.lam scopedU
    (callType (.var rfl) (.lam scopedU (.var rfl)))))

theorem unpack (k : Tm) : Conv (call (.app enc (.var 0)) k) (.app k (.var 0)) := by
  let openBody := Tm.lam K0 (.app (.var 0) (.var 1))
  have b : Conv (.app enc (.var 0)) (.gen openBody) := .beta U _ _
  exact .trans (.app (.trans (.inst U b) (.betaTy openBody U)) .refl)
    (.beta (.arr U U) (.app (.var 0) (.var 1)) k)

theorem inverse : Conv (.app dec (.app enc (.var 0))) (.var 0) := by
  let inner := call (.app enc (.var 1)) identity
  have first : Conv (.app dec (.app enc (.var 0)))
      (call (.app enc (.var 0)) (.lam U inner)) := .beta V0 _ _
  have second : Conv (.app (.lam U inner) (.var 0))
      (call (.app enc (.var 0)) identity) := .beta _ _ _
  exact .trans first (.trans (unpack _) (.trans second
    (.trans (unpack _) (.beta U (.var 0) (.var 0)))))

theorem sameMove {l v x y u w} {a : D v} {b : Deck l} {p : D x} {q : Deck u}
    {r : D y} {s : Deck w} (mv : Move a b p q) (f : Move a b r s) :
    (⟨_,p⟩ : NumberedHead) = ⟨_,r⟩ ∧ (⟨_,q⟩ : NumberedStack) = ⟨_,s⟩ := by
  cases mv <;> cases f <;> exact ⟨rfl,rfl⟩

theorem sameEnding {a b l u v} {z : Deck l} {g : Deck u} {w : Deck v}
    (e : Ending (_a:=a) (_b:=b) z g) (f : Ending (_a:=a) (_b:=b) z w) :
    (⟨_,g⟩ : NumberedStack) = ⟨_,w⟩ := by
  cases e <;> cases f <;> first | rfl | contradiction

theorem sameOpen {ev path d s t w pos n j j' l u u' m k k'}
    {x : Deck l} {y : Deck u} {y' : Deck u'}
    (first : Opening ev path d s t w pos n j x y m k)
    (other : Opening ev path d s t w pos n j' x y' m k') :
    j = j' ∧ k = k' ∧ (⟨_,y⟩ : NumberedStack) = ⟨_,y'⟩ := by
  induction first generalizing j' k' u' with
  | stop h => cases other with | stop e => exact ⟨rfl,rfl,sameEnding h e⟩
  | arr _ _ ih => cases other with | arr _ op =>
      obtain ⟨l,r,u⟩ := ih op
      cases u
      exact ⟨l,r,rfl⟩
  | all _ ih => cases other with | all op =>
      obtain ⟨l,r,u⟩ := ih op
      cases u
      exact ⟨l,r,rfl⟩

variable {i z o f k y hist n m past l} {b : Deck l} {r : Deck f}

theorem step {v x u} {a : D v} {c : D x} {deck : Deck u}
    (run : Run (z:=.ref i z) n m past k y hist a b (.ref o) r)
    (op : Move a b c deck) :
    Run (z:=.ref i z) n m past k y hist c deck (.ref o) r := by
  cases run with
  | done => cases op
  | gate => cases op
  | step _ _ mv h =>
    obtain ⟨f,w⟩ := sameMove op mv
    cases f; cases w; exact h

theorem cross {d s t v u j first g ok} {a : D v} {deck : Deck u}
    (run : Run (v:=.gate d s t v) (z:=.ref i z) n m past k y hist (.gate g ok a) b (.ref o) r)
    (op : Opening past.length g.path d s t g.slots 0 n j b deck m first) :
    Run (z:=.ref i z) j first (⟨g,d,s,t,n,j,m,first⟩::past) k y hist a deck (.ref o) r := by
  cases run with
  | step _ f => cases f
  | gate _ _ mv h =>
    obtain ⟨rfl,rfl,p⟩ := sameOpen op mv
    cases p
    exact h

def ActualCalls (k y : Nat) (hist : List Event) (fs : Fs) :=
  k = 3 ∧ y = 6 ∧ fs[0]? = some (.inst (.rx 2 (.ext 1))) ∧
  hist.reverse.map Event.written = [V0,K0,V0,K0,U] ∧
  hist.reverse.map (fun e => e.tag.birth) = [0,1,0,3,4] ∧
  hist.reverse.map (fun e => e.tag.parent) = [none,some 0,none,some 2,some 3] ∧
  hist.reverse.map Event.start = [0,1,1,2,2] ∧
  hist.reverse.map Event.finish = [1,1,2,2,3]

theorem forced (p0 : Run (z:=.ref i z) 0 1 [] k y hist (start U V0 enc dec)
    (entry base 1 U) (.ref o) r) : ActualCalls k y hist f := by
  have p1 := step (step (step (step (step (step (step p0 .app) .fetch) .lam) .app) .inst) .fetch) .fetch
  have p2 := cross p1 (.all (.arr (extend (by intro i; simp [rootTag]) _ _) (.stop .down)))
  have p3 := step (step (step (step (step (step (step p2 .app) .fetch) .lam) .gen) .lam) .app) .fetch
  have p4 := cross p3 (.arr (reverseSides (extend (by intro i; simp [rootTag]) _ _)) (.stop .cancel))
  have p5 := step (step (step (step (step p4 .lam) .app) .inst) .fetch) .fetch
  have p6 := cross p5 (.all (.arr (extend (by intro i; simp [rootTag]) _ _) (.stop .down)))
  have p7 := step (step (step (step (step (step (step p6 .app) .fetch) .lam) .gen) .lam) .app) .fetch
  have p8 := cross p7 (.arr (reverseSides (extend (by intro i; simp [rootTag]) _ _)) (.stop .cancel))
  have p9 := step (step p8 .lam) .fetch
  have p10 := cross p9 (.all (.arr (extend (reverseSides (reverseSides (extend (by intro i; simp [rootTag]) _ _))) _ _) (.stop .down)))
  have p11 := step (step p10 .fetch) .fetch
  cases p11 with
  | done => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | step _ f => cases f

/-- The history comes from genuine open inversion. Only the last
    demand belongs to the bare fresh name's list. -/
theorem twice :
    ∃ k m hist l o, ∃ deck : Deck l, ∃ y : Rack deck, ∃ log,
      ∃ ink : Palette V0 ⟨⟨1,0⟩,1,[]⟩ [(0,1)],
      Run (z:=.ref 0 (at0 base U)) 0 1 [] k m hist (start U V0 enc dec)
          (entry base 1 U) (.ref o) deck ∧ ActualCalls k m hist l ∧
      Archive ink k m hist log ∧
      log.reverse.map (fun e => e.event.tag.birth) = [0,1,0,3,4] ∧
      allChoices log = [0,1,2] ∧ allBirths log = [1,2,3,4,5] ∧
      ∃ t : Paint (.rx 2 (.ext 1)), Supplied y 0 t ∧ projectLabel t = .later 1 [2] := by
  cases fromRawBoth scopedV encode decode inverse with
  | head head _ _ run _ _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,walk⟩ := head
    obtain ⟨_,_,_,_,_,_,_,out,log,p,_,_,_,_,_,_,_,_,arch,_,_,wires,_⟩ :=
      synchronize walk run
    obtain ⟨a,x,m,loc,_,_,name,_⟩ := wires 0 .first
    have checks := forced run
    have eq : .rx 2 (.ext 1) = a := F.inst.inj (Option.some.inj (checks.2.2.1.symm.trans loc))
    subst a
    simp only [List.append_nil] at arch
    obtain ⟨link,_,cs,gs⟩ := arch.exactNumbers.listed
    obtain ⟨rfl,rfl,_,_,birth,_⟩ := checks
    refine ⟨_,_,_,_,_,_,out,log,p,run,forced run,arch,?_,cs,gs,x,m,name⟩
    rw [link] at birth
    simpa [Function.comp_def] using birth

/-- This derivation uses both η laws after the two outer
    β steps. The inverse argument is a free variable. -/
def long := Tm.lam U (.gen (.lam (.var 0)
  (.app (.inst (.var 1) (.var 0)) (.var 0))))

theorem longType : Has 0 [] long (.arr U U) :=
  .lam scopedU (.gen (.lam (by simp [Ty.ok])
    (.app (.inst (b:=.arr (.var 0) (.var 0)) (.var rfl) (by simp [Ty.ok])) (.var rfl))))

theorem longOpen : Conv (.app identity (.app long (.var 0))) (.var 0) := by
  have a : Conv (.app long (.var 0)) (.gen (.lam (.var 0)
      (.app (.inst (.var 1) (.var 0)) (.var 0)))) := .beta U _ _
  have b := Conv.eta (.var 0) (.inst (.var 0) (.var 0))
  exact .trans (.beta U (.var 0) _) (.trans a (.trans (.gen b) (.etaTy (.var 0))))

theorem etaControl : Everywhere U U base base 0 1 0 1 [] [] (start U U long identity) :=
  fromRawBoth scopedU longType (.lam scopedU (.var rfl)) longOpen

end Colour117.Copied
````
