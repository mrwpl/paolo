import RationalCurves.EveryPoint.Expanded

/-! The contract in both forms. This is a type comparison only. -/
universe u
namespace RationalCurves.EveryPoint

theorem exact_contract : Target.{u} = Expanded.{u} := rfl

#check Target
#check Expanded
#print axioms Target
#print axioms Expanded
#print axioms exact_contract

end RationalCurves.EveryPoint
