# Statements and axiom audit

The [checker](verify.py) compares the declarations below to the [exact axiom lists](axioms.txt) and replays this module with all imports from an empty kernel environment.

````lean
import Target
import TwoDemands

#check TLCA17.noRecursor
#check TLCA17.noUnfold
#print TLCA17.defines
#print TLCA17.realizes
#print TLCA17.retracts
#print TLCA17.positive
#print TLCA17.test
#print axioms TLCA17.noRecursor
#print axioms TLCA17.noUnfold
#print axioms TLCA17.exampleAllowed
#print axioms TLCA17.scopeControl
#print axioms TLCA17.substitute
#print axioms TLCA17.identityControl
#print axioms F17.CarrierAmplification.Continuation.split
#print axioms R2Head.fromRaw
#print axioms FirstPass.sample
#print axioms Cut17.Numbered.liftRun
#print axioms Cut17.Numbered.onePass
#print axioms Cut17.Numbered.nextPass
#print axioms Cut17.Numbered.Test.nonzero
#print axioms Cut17.Numbered.fromRecorded
#check Cut17.Numbered.fromRecorded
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
#print axioms Cut17.Numbered.Shadow.transferWord
#print axioms Cut17.Numbered.Shadow.transferAll
#print axioms Cut17.Numbered.Shadow.routeGoal
#print axioms Cut17.Numbered.Shadow.noRetraction
#print axioms Cut17.Numbered.Shadow.noLaw
#check Cut17.Numbered.Shadow.noRetraction
#check Cut17.Numbered.Shadow.noLaw
#print F17.CarrierAmplification.Continuation.Z
#print F17.Algebra.Law
#print F17.Interaction.recursion
#print F17.Has
#print F17.Conv
#print axioms Cut17.Numbered.Shadow.signature
#print axioms Cut17.Numbered.Shadow.Exercise.tried
#print axioms Cut17.Numbered.Shadow.Exercise.failInverse
#print axioms Cut17.Numbered.Shadow.Exercise.failRule
#print axioms Cut17.Numbered.Shadow.Exercise.selfControl
#print axioms Cut17.Numbered.Shadow.Exercise.reverse
#print axioms Cut17.Numbered.Shadow.Parameter.noParameter
#print axioms Cut17.Numbered.Shadow.Parameter.noSharedLaw
#print axioms Cut17.Numbered.Shadow.Parameter.bothTyped
#check Cut17.Numbered.Shadow.Parameter.noParameter
#check Cut17.Numbered.Shadow.Parameter.noSharedLaw
#print axioms Cut17.Numbered.Shadow.Parameter.peel
#print axioms Cut17.Numbered.Shadow.Parameter.identityOK
````
