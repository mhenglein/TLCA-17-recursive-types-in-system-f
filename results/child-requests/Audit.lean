import Lean
import FrontierResearch.ChildRequests.Result

open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  let mut count := 0
  let mut modules := 0
  for mod in env.header.moduleNames do
    if !(`FrontierResearch.ChildRequests).isPrefixOf mod then continue
    let some idx := env.getModuleIdx? mod | throwError "module missing"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let ax ← collectAxioms n
      for a in ax do
        unless [`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "unexpected axiom {a} for {n}"
    IO.println s!"{mod} {names.size} declarations"
    count := count + names.size
    modules := modules + 1
  unless count > 0 && modules == 19 do throwError "incomplete audit"
  IO.println s!"Checked {count} declarations in {modules} modules"

#print axioms F17.ChildRequests.flexible
#print axioms F17.ChildRequests.listAt
#print axioms F17.ChildRequests.limit
#print axioms F17.ChildRequests.giveVal
#print axioms F17.ChildRequests.runVal
#print axioms F17.ChildRequests.Trial.diff
#print axioms F17.ChildRequests.necessary
#print axioms F17.ChildRequests.transport
#print axioms F17.ChildRequests.replace
#print axioms F17.ChildRequests.noSplit
#print axioms F17.ChildRequests.Church.check
#print axioms F17.ChildRequests.Church.cannot
#print axioms F17.ChildRequests.Church.also
#print axioms F17.ChildRequests.Pack.typed
#print axioms F17.ChildRequests.Pack.law
#print axioms F17.ChildRequests.Pack.entry
#print axioms F17.ChildRequests.Pack.undo
#print axioms F17.ChildRequests.Pack.forward
#print axioms F17.ChildRequests.Pack.getBack
#print axioms F17.ChildRequests.Pack.exclusive
#print axioms F17.ChildRequests.Pack.allInputs
#print axioms F17.ChildRequests.Pack.recover
#print axioms F17.ChildRequests.Pack.answer
#print axioms F17.ChildRequests.Pack.both
#print axioms F17.ChildRequests.Pack.missing
#print axioms F17.ChildRequests.Pack.avoids
#print axioms F17.ChildRequests.Pack.absent
#print axioms F17.ChildRequests.Pack.hidden
#print axioms F17.ChildRequests.Pack.checkChild
#print axioms F17.ChildRequests.Pack.outside
#print axioms F17.ChildRequests.Pack.admitted
#print axioms F17.ChildRequests.Pack.noTrace
#print axioms F17.ChildRequests.Pack.noDecoder
#print axioms F17.ChildRequests.Pack.unlimited
#print axioms F17.ChildRequests.Pack.control
#print axioms F17.ChildRequests.required

-- At the very input where every decoder fails, the encoder still
-- has an output at exactly the right singleton and no other bag.
open F17 F17.ChildRequests.Pack F17.ExactResources F17.TraceRelabeling
open F17.FiniteSpecialisation.Relative (T)
example :
    let p := test forest 0 1 (leaf 0)
    (∃ q, ∀ l, table forest enc q l ↔ l = single p) ∧
    ∀ d, Has 0 [] d (.arr N (T N)) → ∀ q, ¬trace forest enc d p q :=
  ⟨allInputs _ _,fun _ h q => noTrace (W := forest) (i := 0) (j := 1) (by decide) _ q h⟩
