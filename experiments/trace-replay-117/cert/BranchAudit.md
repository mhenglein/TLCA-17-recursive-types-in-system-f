# cert/BranchAudit.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import AllPasses
import CheckTree

#check CheckTree.leaf
#check Cut17.Numbered.fromRaw
#check Cut17.Numbered.onePass
#check Cut17.Numbered.nextPass
#print Cut17.Numbered.Needed
#print axioms CheckTree.leaf
#print axioms Cut17.Numbered.fromRaw
#print axioms Cut17.Numbered.onePass
#print axioms Cut17.Numbered.nextPass
#print axioms Cut17.Numbered.Test.nonzero
#print axioms Cut17.Numbered.sufficient
#check Cut17.Numbered.allPasses
#print axioms Cut17.Numbered.uniqueBirth
#print axioms Cut17.Numbered.propagate
#print axioms Cut17.Numbered.allPasses

````
