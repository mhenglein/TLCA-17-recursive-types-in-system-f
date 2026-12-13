import FrontierResearch.SelectorReader.Sound

/-! A term input cannot contain a type key. A type argument exposes
exactly one key. Test only observations possible on such inputs. -/
namespace F17.SelectorReader
open Pure.Model
open Height (sub)
open Tags (Can ap bot cb cp point closedAp)
open ProperSubtree.Interval (Pred)

def Clean (x : D) := ∀ t, ¬ x (key t)
def Legal (x : D) := Closed x ∧ (Clean x ∨ ∃ t, x = code t)

theorem tagLegal (t) : Legal (code t) := ⟨cp _,.inr ⟨t,rfl⟩⟩
theorem bottomLegal : Legal bot := ⟨cb,.inl (fun _ h => h)⟩

theorem unique {x s t} (l : Legal x) (u : x (key s)) (v : x (key t)) : s = t := by
  rcases l.2 with p | ⟨i,rfl⟩
  · exact False.elim (p _ u)
  exact ((hit _ _).mp u).symm.trans ((hit _ _).mp v)

theorem low {x} (c : Closed x) (v : Clean x) : ¬ x .ground :=
  fun h => v I (c (Square.greatest _) h)

theorem fails (t) : ¬ Ent (challenge t) .ground := by
  intro h
  obtain ⟨_,v,_⟩ := (view h).1 .ground (by simp [challenge,dom])
  simp [dom] at v

theorem codeLow (t) : ¬ code t .ground := by
  intro h
  obtain ⟨_,v,_⟩ := (view h).1 (challenge t) (by simp [key,dom])
  simp [dom] at v

theorem legalLow {x} (l : Legal x) : ¬ x .ground := by
  rcases l.2 with h|⟨i,rfl⟩
  · exact low l.1 h
  exact codeLow _

def tick := point (Tags.token 0)

theorem supply (t s) : code t (challenge s) :=
  Ent.arrow (by
    intro a h
    simp [dom,key] at h
    exact ⟨.ground,by simp [dom,challenge],Square.greatest _⟩) (Square.greatest _)

theorem tickSupplies (t) : tick (challenge t) :=
  Ent.arrow (fun a h => ⟨a,h,.refl⟩) (Square.greatest _)

inductive Visible : Tok → Prop
  | stop : Visible .ground
  | next {us b x} : Legal x → Fits x us → Visible b → Visible (.arr us b)

theorem keyVisible (t) : Visible (key t) :=
  .next (tagLegal I) (by intro a h; simp at h; subst a; exact supply _ _) .stop

def below (x y : D) := ∀ a, Visible a → x a → y a
theorem below.refl (x) : below x x := fun _ _ h => h
theorem below.trans {x y z} (h : below x y) (g : below y z) : below x z :=
  fun a o u => g a o (h a o u)
theorem below.ofSub {x y} (h : sub x y) : below x y := fun a _ => h a
theorem below.app {f g x} (h : below f g) (u : Legal x) : below (ap f x) (ap g x) := by
  rintro a v ⟨us,k,y⟩
  exact ⟨us,h _ (.next u y v) k,y⟩
theorem below.clean {x y} (h : below x y) (k : Clean y) : Clean x :=
  fun t v => k t (h _ (keyVisible t) v)

theorem tickSmall : below tick bot := by
  intro a v h
  cases v with
  | stop => exact Tags.noGround 0 h
  | @next us b x l p _ =>
    obtain ⟨u,m,e⟩ := (view h).1 .ground (by simp [Tags.token,dom])
    exact legalLow l (l.1 e (p _ m))

structure Good (A : Pred) : Prop where
  down : ∀ ⦃x y⦄, below x y → A y → A x
  cap : ∀ ⦃x⦄, Closed x → A x → Clean x

def principal (x : D) : Can := ⟨fun f => below f x,fun _ _ h => False.elim h⟩
def small := principal bot

theorem principalGood {x} (h : Clean x) : Good (principal x).holds :=
  ⟨fun _ _ v w => v.trans w,fun _ _ v => below.clean v h⟩

theorem smallGood : Good small.holds := principalGood (fun _ h => h)

theorem Good.legal {A x} (g : Good A) (p : Closed x) (u : A x) : Legal x :=
  ⟨p,.inl (g.cap p u)⟩

end F17.SelectorReader
