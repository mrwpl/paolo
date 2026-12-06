import FanoThreefolds

universe u
namespace FanoThreefolds.PanelE

#check genusTwoRecognitionStatement_proved.{u}
example : GenusTwoRecognitionStatement.{u} := genusTwoRecognitionStatement_proved.{u}
set_option maxRecDepth 8000 in
example : Audit.ExpandedGenusTwoRecognition.{u} := genusTwoRecognitionStatement_proved.{u}

#check genusTwoConstructionStatement_proved.{u}
example : GenusTwoConstructionStatement.{u} := genusTwoConstructionStatement_proved.{u}
set_option maxRecDepth 8000 in
example : Audit.ExpandedGenusTwoConstruction.{u} := genusTwoConstructionStatement_proved.{u}

#check genusTwoExistenceStatement_proved.{u}
example : GenusTwoExistenceStatement.{u} := genusTwoExistenceStatement_proved.{u}
set_option maxRecDepth 8000 in
example : ExpandedGenusTwoExistence.{u} := genusTwoExistenceStatement_proved.{u}

end FanoThreefolds.PanelE

#print axioms FanoThreefolds.PanelE.sexticLine
#print axioms FanoThreefolds.PanelE.sexticLineInvertible
#print axioms FanoThreefolds.PanelE.sexticSituation
#print axioms FanoThreefolds.PanelE.sexticIdeal
#print axioms FanoThreefolds.PanelE.sexticSquareDualIso
#print axioms FanoThreefolds.PanelE.sexticPairing
#print axioms FanoThreefolds.PanelE.SexticDoubleCover
#print axioms FanoThreefolds.PanelE.sexticDoubleProjection
#print axioms FanoThreefolds.PanelE.sexticOddProduct
#print axioms FanoThreefolds.PanelE.HasSexticPushforwardAlgebra
#print axioms FanoThreefolds.PanelE.IsSmoothSexticBranch
#print axioms FanoThreefolds.PanelE.SexticBranchIdealAgreement
#print axioms FanoThreefolds.PanelE.GenusTwoRecognitionStatement
#print axioms FanoThreefolds.PanelE.SexticDoubleSolidConclusion
#print axioms FanoThreefolds.PanelE.GenusTwoConstructionStatement
#print axioms FanoThreefolds.PanelE.Audit.sexticEquationIdeal
#print axioms FanoThreefolds.PanelE.Audit.ExpandedSexticAlgebra
#print axioms FanoThreefolds.PanelE.Audit.ExpandedGenusTwoRecognition
#print axioms FanoThreefolds.PanelE.Audit.ExpandedSexticInvariants
#print axioms FanoThreefolds.PanelE.Audit.ExpandedGenusTwoConstruction
#print axioms FanoThreefolds.PanelE.SexticParameters.Index
#print axioms FanoThreefolds.PanelE.SexticParameters.CoefficientRing
#print axioms FanoThreefolds.PanelE.SexticParameters.ParameterSpace
#print axioms FanoThreefolds.PanelE.SexticParameters.parameterMap
#print axioms FanoThreefolds.PanelE.SexticParameters.fermat
#print axioms FanoThreefolds.PanelE.GenusTwoExistenceStatement
#print axioms FanoThreefolds.PanelE.ExpandedGenusTwoExistence
#print axioms FanoThreefolds.PanelE.sexticBranchIdealAgreement
#print axioms FanoThreefolds.PanelE.sexticNativeAlgebra
#print axioms FanoThreefolds.PanelE.sexticIso_preserves_polarization
#print axioms FanoThreefolds.PanelE.quadraticBranch_smooth_of_coverSmooth
#print axioms FanoThreefolds.PanelE.sexticBranchSmooth_of_nativeCoverSmooth
#print axioms FanoThreefolds.PanelE.quadraticOdd_squareEvaluation
#print axioms FanoThreefolds.PanelE.sexticPairing_surjective
#print axioms FanoThreefolds.PanelE.sexticEquation_ne_zero
#print axioms FanoThreefolds.PanelE.sexticEquation_of_coverAlgebra
#print axioms FanoThreefolds.PanelE.sexticAlgebra_iso_over
#print axioms FanoThreefolds.PanelE.genusTwoRecognitionStatement_proved
#print axioms FanoThreefolds.PanelE.sexticCartier
#print axioms FanoThreefolds.PanelE.sexticSmoothOfBranch
#print axioms FanoThreefolds.PanelE.sexticConnectedOfAlgebra
#print axioms FanoThreefolds.PanelE.sexticCoverGeometry
#print axioms FanoThreefolds.PanelE.sexticRankTwo
#print axioms FanoThreefolds.PanelE.sexticCube
#print axioms FanoThreefolds.PanelE.sexticTwistPushforward
#print axioms FanoThreefolds.PanelE.sexticTwistCohomology
#print axioms FanoThreefolds.PanelE.sexticTopReflection
#print axioms FanoThreefolds.PanelE.sexticCanonical
#print axioms FanoThreefolds.PanelE.sexticAnticanonical
#print axioms FanoThreefolds.PanelE.sexticRamificationCharts
#print axioms FanoThreefolds.PanelE.isIso_ramification_map_of_quotient_charts
#print axioms FanoThreefolds.PanelE.sexticRamification
#print axioms FanoThreefolds.PanelE.sexticBranchConnected
#print axioms FanoThreefolds.PanelE.sexticRamificationAmple
#print axioms FanoThreefolds.PanelE.sexticGreatestRootOne
#print axioms FanoThreefolds.PanelE.sexticPicardOfTwiceInHyperplane
#print axioms FanoThreefolds.PanelE.sexticInvariants
#print axioms FanoThreefolds.PanelE.genusTwoConstructionOfBranchAgreement
#print axioms FanoThreefolds.PanelE.genusTwoConstructionStatement_proved
#print axioms FanoThreefolds.PanelE.SexticParameters.card_index
#print axioms FanoThreefolds.PanelE.SexticParameters.changeForm
#print axioms FanoThreefolds.PanelE.SexticParameters.changeForm_comp
#print axioms FanoThreefolds.PanelE.SexticParameters.universalForm
#print axioms FanoThreefolds.PanelE.SexticParameters.universal_coeff
#print axioms FanoThreefolds.PanelE.SexticParameters.some_coefficient
#print axioms FanoThreefolds.PanelE.SexticParameters.evalCoeffs
#print axioms FanoThreefolds.PanelE.SexticParameters.specialize_universal
#print axioms FanoThreefolds.PanelE.SexticParameters.pderiv_fermat
#print axioms FanoThreefolds.PanelE.SexticParameters.fermat_nonzero
#print axioms FanoThreefolds.PanelE.SexticParameters.fermat_smooth
#print axioms FanoThreefolds.PanelE.SexticParameters.P
#print axioms FanoThreefolds.PanelE.SexticParameters.line
#print axioms FanoThreefolds.PanelE.SexticParameters.branch
#print axioms FanoThreefolds.PanelE.SexticParameters.project
#print axioms FanoThreefolds.PanelE.SexticParameters.ambient_cartesian
#print axioms FanoThreefolds.PanelE.SexticParameters.branch_comap
#print axioms FanoThreefolds.PanelE.SexticParameters.branch_cartesian
#print axioms FanoThreefolds.PanelE.SexticParameters.prescribed_branch_fibre
#print axioms FanoThreefolds.PanelE.SexticParameters.relativeCartier_of_unit_coeff
#print axioms FanoThreefolds.PanelE.SexticParameters.fullSmoothOpen
#print axioms FanoThreefolds.PanelE.SexticParameters.smoothOpen_field_fibre
#print axioms FanoThreefolds.PanelE.SexticParameters.ChartRing
#print axioms FanoThreefolds.PanelE.SexticParameters.chartScalar
#print axioms FanoThreefolds.PanelE.SexticParameters.chartInclusion
#print axioms FanoThreefolds.PanelE.SexticParameters.chartForm
#print axioms FanoThreefolds.PanelE.SexticParameters.unit_chart_coeff
#print axioms FanoThreefolds.PanelE.SexticParameters.chart_flat
#print axioms FanoThreefolds.PanelE.SexticParameters.chartGood
#print axioms FanoThreefolds.PanelE.SexticParameters.goodOpen
#print axioms FanoThreefolds.PanelE.SexticParameters.chart_form_specializes
#print axioms FanoThreefolds.PanelE.SexticParameters.chart_equation_nonzero
#print axioms FanoThreefolds.PanelE.SexticParameters.chart_mem_iff
#print axioms FanoThreefolds.PanelE.SexticParameters.mem_goodOpen_iff
#print axioms FanoThreefolds.PanelE.genusTwo_sexticParameterOpen
#print axioms FanoThreefolds.PanelE.genusTwo_parameter_cover_of_construction
#print axioms FanoThreefolds.PanelE.genusTwoExistence_of_construction
#print axioms FanoThreefolds.PanelE.genusTwoExistenceStatement_proved
#print axioms FanoThreefolds.PanelE.genusTwoFermatDoubleSolid
