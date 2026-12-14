import FanoThreefolds.NativeGenusSixConstructionSpecialBranchRings
import FanoThreefolds.NativeGenusSixConstructionSpecialOddSection
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic

open AlgebraicGeometry CategoryTheory TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (degreeSection twistingSheaf)
open FanoThreefolds.PanelG.RegularCut (equationIdeal cutTwist cutBaseInvertible cutTwistInvertible)

universe u

namespace FanoThreefolds.PanelE.GenusSix.DirectionChart

attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible recognitionDivisorInvertible
variable {k : Type u} [Field k]

private theorem pulledEquation_on_chart {n d : ℕ} {Z : Scheme.{u}}
    (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    (F : polyGrading k n d) (a : Fin (n+1)) :
    ((equationIdeal F).comap j).ideal ⟨subschemeChart j a, isAffineOpen_subschemeChart j a⟩ =
      Ideal.span {chartPresentation j a (dehomCoeff k a F.val)} := by
  let U : (AlgebraicGeometry.Proj (polyGrading k n)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k n) (MvPolynomial.X a), isAffineOpen_basicOpen_X (R := k) a⟩
  let V : Z.affineOpens := ⟨subschemeChart j a, isAffineOpen_subschemeChart j a⟩
  have ambient : (equationIdeal F).ideal U = Ideal.span {sectionsChartEquiv k a (dehomCoeff k a F.val)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (equationIdeal F), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k F _ (Scheme.IdealSheafData.ker_subschemeι _) a
  have generator : (j.appLE U.1 V.1 le_rfl).hom (sectionsChartEquiv k a (dehomCoeff k a F.val)) =
      chartPresentation j a (dehomCoeff k a F.val) :=
    ConcreteCategory.congr_hom (j.appLE_eq_app (U := U.1))
      (sectionsChartEquiv k a (dehomCoeff k a F.val))
  rw [Stacks.IdealSheaf.ideal_comap_appLE (equationIdeal F) j U V le_rfl, ambient,
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z : Γ(Z,V.1) => Ideal.span ({z} : Set Γ(Z,V.1))) generator

variable [CharZero k] {ι : Type*} (G : ι → polyGrading k 6 2) (F : polyGrading k 7 2)

/-- The branch on the direction variety is the restriction of the actual completed-square quadratic. -/
noncomputable def branchIdeal : (closedQuadrics G).subscheme.IdealSheafData :=
  (equationIdeal (Square.branchForm F)).comap (dirIncl G)

/-- The ramification scheme is cut out by the translated homogeneous vertex coordinate upstairs. -/
noncomputable def ramificationIdeal : (closedQuadrics (fullForms G F)).subscheme.IdealSheafData :=
  (equationIdeal (translatedVertexForm F)).comap (sheetIncl G F)

theorem branchIdeal_on_chart (a : Fin 7) :
    (branchIdeal G F).ideal ⟨dirChart G a, isAffineOpen_subschemeChart (dirIncl G) a⟩ =
      Ideal.span {branchValue G F a} :=
  pulledEquation_on_chart (dirIncl G) (Square.branchForm F) a

theorem ramificationIdeal_on_chart (a : Fin 7) :
    (ramificationIdeal G F).ideal ⟨sheetChart G F a, isAffineOpen_subschemeChart (sheetIncl G F) a.succ⟩ =
      Ideal.span {vertexRatio G F a} :=
  pulledEquation_on_chart (sheetIncl G F) (translatedVertexForm F) a.succ

theorem ramificationIdeal_eq_zeroScheme :
    ramificationIdeal G F = zeroScheme _ (cutTwist (sheetIncl G F) 1) (translatedVertexSection G F) :=
  (Stacks.Divisors.zeroScheme_pullback (sheetIncl G F) (twistingSheaf (polyGrading k 7) 1)
    (degreeSection (polyGrading k 7) 1 (translatedVertexForm F))).symm

/-- The whole schematic inverse image of the branch is precisely twice the
actual translated-vertex divisor. -/
theorem special_ramification_square (hc : Square.vertexScalar F ≠ 0) :
    (branchIdeal G F).comap (specialProjection G F hc) = (ramificationIdeal G F)^2 := by
  let π := specialProjection G F hc
  let D := branchIdeal G F
  let R := ramificationIdeal G F
  let U (a : Fin 7) : (closedQuadrics G).subscheme.affineOpens :=
    ⟨dirChart G a, isAffineOpen_subschemeChart (dirIncl G) a⟩
  let V (a : Fin 7) : (closedQuadrics (fullForms G F)).subscheme.affineOpens :=
    ⟨sheetChart G F a, isAffineOpen_subschemeChart (sheetIncl G F) a.succ⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V (specialDirectionCover G F hc)
  intro a
  have restriction : (D.comap π).ideal (V a) = (D.ideal (U a)).map (baseChartMap G F hc a) := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE D π (U a) (V a) (specialProjection_preimage G F hc a).ge]
    exact congrArg (Ideal.map · (D.ideal (U a))) (congrArg CommRingCat.Hom.hom (specialProjection_appLE G F hc a))
  have power : (R^2).ideal (V a) = (R.ideal (V a))^2 := Submodule.toSubMulAction_inj.mp rfl
  change (D.comap π).ideal (V a) = (R^2).ideal (V a)
  rw [restriction, power, show D.ideal (U a) = _ from branchIdeal_on_chart G F a,
    show R.ideal (V a) = _ from ramificationIdeal_on_chart G F a, Ideal.map_span,
    Set.image_singleton, (special_branch_chart G F hc a).1, Ideal.span_singleton_pow]

end FanoThreefolds.PanelE.GenusSix.DirectionChart
