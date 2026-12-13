import FrontierResearch.Worlds.Early

namespace F17.Stages
open Pure.Model Tags Tags.Boundary

def free : Assignment := fun _ => ⟨fun _ => True, trivial⟩
def input := point (test (P carrier))

/-- At the early tag the witness produces bottom. At all later tags,
    the answer variable ranges over the entire model. -/
theorem inputEarly : early (P carrier) initial free input := by
  constructor
  · intro i _ c x _ _ k _ _
    exact trivial
  · intro c d
    have miss0 : ¬ Fits bot [token 0] := fun e => e (token 0) (by simp)
    have h : ap input bot = bot :=
      miss [token 0] (.arr [] (test (carrier.liftAt 0))) cb miss0
    rw [h]
    exact ⟨basic _ _ _ _,base _ _ _⟩

/-- An early I passes the ordinary all-tags test at I, independently
    of how the free answer variable is interpreted. -/
theorem argument {k : D} (h : late (.arr I (.var 0)) initial k) :
    early (.arr I (.var 0)) initial free k := by
  constructor
  · intro u _ _; exact trivial
  · intro u hu p
    have hi : late I initial u := by
      intro i _ c x hx q
      exact p.1 i trivial c x hx q
    exact ⟨trivial,h u hu hi⟩

theorem pass {f : D} (h : early carrier initial free f) : late carrier initial f := by
  intro k hk p
  exact (h.2 k hk (argument p)).2

/-- No carrier of the exact form ((∀B. B → B) → A) → A can work,
    even with arbitrary impredicative type arguments inside C and D. -/
theorem noCallback {n c d} (h : Embeds n (P carrier) carrier c d) : False := by
  let ρ : Env := fun _ => input
  have r : Valid ρ := fun _ => cp _
  have g : Valid emptyTags := fun _ => cb
  have hc := typing h.code (σ := initial) (τ := free) r (by intro i a e; simp at e)
  have p := pass (hc.2 input (cp _) inputEarly)
  have hd : late (.arr carrier (P carrier)) initial (val d emptyTags ρ) :=
    closedMap h.decode r (W := allTags) trivial
  have out := hd _ (closedAp (closedVal c g r) input) p
  have eq := sound h.left g r
  change ap (val d emptyTags ρ) (ap (val c emptyTags ρ) input) = input at eq
  rw [eq] at out
  exact fails (P carrier) out

end F17.Stages
