# cert/BranchAudit.lean · conditional replay test

Reconstruct with [check.sh](../check.sh) outside this checkout.

````lean
import Node
import Length
import Paint
import Region
import TwoDemands
import Components
import SuffixTests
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
#check Cut17.Numbered.Shadow.suffix
#check Cut17.Numbered.Shadow.fromEquation
#print axioms Cut17.Numbered.Shadow.recover
#print axioms Cut17.Numbered.Shadow.suffix
#print axioms Cut17.Numbered.Shadow.oddPass
#print axioms Cut17.Numbered.Shadow.fromEquation
#print axioms Cut17.Numbered.Shadow.Test.valid
#print axioms Cut17.Numbered.Shadow.Test.identityControl
#check Cut17.Numbered.Shadow.togetherAt
#check Cut17.Numbered.Shadow.strictPart
#print axioms Cut17.Numbered.Shadow.actualRange
#print axioms Cut17.Numbered.Shadow.togetherAt
#print axioms Cut17.Numbered.Shadow.noJoin
#print axioms Cut17.Numbered.Shadow.findPart
#print axioms Cut17.Numbered.Shadow.directed
#print axioms Cut17.Numbered.Shadow.strictPart
#print axioms Cut17.Numbered.Shadow.Check.checked
#print axioms Cut17.Numbered.Shadow.Check.separate
#check Cut17.Numbered.Shadow.simultaneous
#check Cut17.Numbered.Shadow.projectedStrict
#check Cut17.Numbered.Shadow.nextRoot
#print Cut17.Numbered.Shadow.RouteGoal
#print axioms Cut17.Numbered.Shadow.conclude
#print axioms Cut17.Numbered.Shadow.simultaneous
#print axioms Cut17.Numbered.Shadow.projectedStrict
#print axioms Cut17.Numbered.Shadow.extendRegion
#print axioms Cut17.Numbered.Shadow.nextRoot
#print axioms Cut17.Numbered.Shadow.follow
#print axioms Cut17.Numbered.Shadow.lengthAt
#print axioms Cut17.Numbered.Shadow.fullLength
#print axioms Cut17.Numbered.Shadow.ownedVisit
#print axioms Cut17.Numbered.Shadow.Stop.paint
#print axioms Cut17.Numbered.Shadow.belowReady
#print axioms Cut17.Numbered.Shadow.selectRoot

````
