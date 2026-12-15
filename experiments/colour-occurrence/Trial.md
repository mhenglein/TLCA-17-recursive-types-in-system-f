# Exercise two consecutive openings on a real identity retraction

Lean test for [#117](../../notes/colour-occurrence.md). Run with [check.py](check.py).

````lean
import Stop
import BaseE

namespace Colour117.Trial
open F17 FirstPass Cut17.Numbered Cut17.Numbered.Shadow.Check

def ident : Tm := .lam outer (.var 0)
theorem scopeOuter : outer.ok 0 := by simp [outer,sub,dom,Ty.ok]
theorem typed : Has 0 [] ident (.arr outer outer) := .lam scopeOuter (.var rfl)
theorem inverse : Conv (.app ident (.app ident (.var 0))) (.var 0) :=
  .trans (.beta outer _ _) (.beta outer (.var 0) (.var 0))

theorem thenReady {v l u k} (r : Ready v l) (w : Local v l u k) : Ready u k := by
  cases w <;> obtain ⟨_,_,step,good⟩ := advance r <;> cases step <;> exact good

theorem strip {v l n m past k h hist z f} {a : D v} {b : Deck l} {e : D z} {w : Deck f}
    (t : W v (at0 base outer)) (u : Fit (at0 base outer) l)
    (run : Run n m past k h hist a b e w) :
    Run n m past k h hist (appD (closedCode ident) a) b e w := by
  have r : Ready (applyV (close ident) v) l := ⟨_,appW (closed typed) t,u⟩
  have t₁ := thenReady r .app
  have t₂ := thenReady t₁ .fetch
  have t₃ := thenReady t₂ .lam
  have t₄ := thenReady t₃ .fetch
  exact .step r .app .app (.step t₁ .fetch .fetch (.step t₂ .lam .lam
    (.step t₃ .fetch .fetch (.step t₄ .fetch .fetch run))))

def initialDeck := start outer outer ident ident
def x₀ := FirstPass.V.ref 0 (at0 base outer)
theorem first : Run (z:=x₀) 0 1 [] 1 2 [e₀] initialDeck
    (entry base 1 outer) (.ref 0) out₀ := by
  have h : W x₀ (at0 base outer) := .ref (well safe 0 _)
  have w := appW (closed typed) h
  have g : Good base base := ⟨safe,safe,fun _ => .eq⟩
  have init := startFit base safe (fun _ => trivial) 1 outer
  have fit : Fit (at0 base outer) Cut17.Numbered.Shadow.Check.one := by
    have l : Safe left := push safe (a:=.ext 1) trivial
    have w : W x (at0 left sub) := .ref (well l 0 _)
    refine .inst trivial ?_
    rw [openRead safe]
    exact .app (.gate (rev (grow g (a:=.ext 1) trivial 0)) w) (.down (.stop (.done trivial)))
  exact strip (.gate g w) init (.gate ⟨_,.gate g w,init⟩
    (.all (.arr (.done .down))) op₀ (strip h fit (.done ⟨_,h,fit⟩)))

def child : D (.gate sub left right x) := .gate g align (.ref 2)
theorem selected : Selected out₀ 1 child := .inst .here
theorem slot : Pick (showEnv base) outer (drop Cut17.Numbered.Shadow.Check.one)
    1 sub (add (showEnv base) (.ext 1)) (.ref 2) := .all trivial .here

def initialPoint : From := ⟨⟨1,0⟩,1,[]⟩
abbrev Plans := Palette outer initialPoint [(0,1)]

/-- The real second opening uses the gate created in the first.
    Both lists and their parent history are forced on identity maps. -/
theorem linked :
    ∃ p q : Plans, ∃ l₀ l₁, ∃ y₀ : Rack out₀, ∃ y₁ : Rack out₁, ∃ arg : Tape child,
      Picked y₀ 1 arg ∧ InTape initialPoint.cut l₀ arg ∧
      Archive p 1 2 [e₀] l₀ ∧ Archive q 2 3 [e₁,e₀] (l₁ ++ l₀) ∧
      ∃ a : Paint (.rx 0 (.ext 1)), ∃ b : Paint (.rx 1 (.ext 3)),
        Supplied y₀ 0 a ∧ Supplied y₁ 0 b ∧
        projectLabel a = .later 1 [0] ∧ projectLabel b = .later 3 [1] ∧
        (∀ plan, (q plan).bit 0 = (p plan).bit 0) ∧
        allChoices (l₁ ++ l₀) = [0,1] ∧ allBirths (l₁ ++ l₀) = [1,2] := by
  have both := fromRawBoth scopeOuter typed typed inverse
  cases both with
  | head head _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,walk⟩ := head
    obtain ⟨_,_,_,_,_,_,_,y₀,l₀,p,_,_,_,_,_,_,_,_,h₀,_,stack,at₀,kids⟩ :=
      synchronize walk first
    obtain ⟨arg,pick,next⟩ := kids _ _ _ _ slot child selected
    obtain ⟨_,_,_,_,_,_,_,y₁,l₁,q,_,_,_,_,_,_,_,done,h₁,_,_,at₁,_⟩ :=
      synchronize next second
    obtain ⟨a,x,m,loc,_,_,name,_⟩ := at₀ 0 .first
    obtain ⟨b,y,n,loc',_,_,name',_⟩ := at₁ 0 .first
    have k : .rx 0 (.ext 1) = a := F.inst.inj (Option.some.inj loc)
    have j : .rx 1 (.ext 3) = b := F.inst.inj (Option.some.inj loc')
    subst a
    subst b
    simp only [List.append_nil] at stack h₀ h₁
    have ages := h₁.exactNumbers.listed
    exact ⟨p,q,l₀,l₁,y₀,y₁,arg,pick,stack.picked pick,h₀,h₁,x,y,m,n,name,name',
      fun plan => (done plan).1.1 0 (Nat.zero_lt_succ _),ages.2.2.1,ages.2.2.2⟩

end Colour117.Trial
````
