import FrontierResearch.ArbitraryCarrier.Controls

/-! A countable obstruction can miss a specific forbidden omission.
If every predicate containing v is allowed, put v into the reader
and intersect the resulting choice with the actual carrier. -/
namespace F17.ArbitraryCarrier
open Pure.Model Diagonal FiniteSpecialisation
open Tags (Can initial bot cb closedAp)

theorem noBoundAt {n : Ty} {W c r v} (o : n.ok 0) (a : Ready W n)
    (hc : Has 0 [] c (.arr (F17.P n) n)) (hr : Has 0 [] r (iterator n (F17.P (.var 0))))
    (law : iterLaw n c r) (hv : carrier W n v) (allow : ∀ q : Can, q.holds v → W n q)
    (A) : ¬ dominates W n (inside W n) A := by
  intro d
  obtain ⟨xs,hx⟩ := Classical.axiomOfChoice d.1
  let ys : Nat → D := fun i => Nat.casesOn i v xs
  have good : ∀ i, carrier W n (ys i) := by
    rintro (_|i)
    · exact hv
    · exact (hx i).1
  obtain ⟨q,h⟩ := iterationTrace o a hc hr law good
  let q' : Can := ⟨fun z => q.holds z ∧ carrier W n z, q.base,cb,basic _ _ _⟩
  have perm : W n q' := allow q' ⟨h.covers 0,hv⟩
  have sub : inside W n q' := fun _ t => t.2.2
  have miss : proper W n q' := ⟨perm,_,h.parentPasses,fun t => h.omits t.1⟩
  obtain ⟨i,b⟩ := d.2 q' miss sub
  exact (hx i).2 (b _ (hx i).1 ⟨h.covers (i+1),(hx i).1⟩)

theorem jointLimit (A) : ¬ dominates jointPolicy Joint.N (inside jointPolicy Joint.N) A :=
  noBoundAt Joint.closedN jointReady Joint.types.1 Joint.types.2.2 jointLaw
    (v := start Joint.N Joint.make)
    ⟨closedAp (closedRaw _ _) _,Joint.Probes.passes (.one (.var 5)) _⟩
    (fun _ h _ => Or.inl h) A

end F17.ArbitraryCarrier
