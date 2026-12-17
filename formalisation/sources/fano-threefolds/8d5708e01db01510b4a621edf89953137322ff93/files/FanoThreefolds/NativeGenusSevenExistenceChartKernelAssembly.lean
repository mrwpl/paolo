import FanoThreefolds.NativeGenusSevenExistenceFamilyPivot
import FanoThreefolds.NativeGenusSevenExistenceSpinorGraphKernel
import FanoThreefolds.NativeGenusSevenExistenceQuotientKernel
import FanoThreefolds.NativeGenusSevenExistencePolynomialExtension

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable (k : Type u) [Field k]

abbrev chartExtension (m : Fin 16) :=
  PolynomialExtension.extend Index (Flag.graphAlgebra (k := k) m)

abbrev relativeRow (m : Fin 16) (i : Fin 7) :=
  chartExtension k m (dehomCoeff (Coeff k) m (universalForm k i).val)

abbrev relativeRing (m : Fin 16) :=
  MvPolynomial Flag.Vars.{u} (Coeff k) ⧸ Ideal.span (Set.range (relativeRow k m))

theorem relativeChart_cover :
    (⨆ t : Fin 16, subschemeChart (familyIdeal k).subschemeι t) = ⊤ :=
  iSup_subschemeChart_eq_top (familyIdeal k).subschemeι

/-- Presentation of the family chart by the seven equations on the ten-dimensional spinor cell. -/
abbrev quotientChart (m : Fin 16) : MvPolynomial (Fin 15) (Coeff k) →+* relativeRing k m :=
  (Ideal.Quotient.mk (Ideal.span (Set.range (relativeRow k m)))).comp (chartExtension k m)

private theorem quotientChart_kernel (m : Fin 16) :
    RingHom.ker (quotientChart k m) = familyChartAmbientIdeal k m ⊔ familyChartRowIdeal k m := by
  let r (i : Fin 7) := dehomCoeff (Coeff k) m (universalForm k i).val
  have onto : Function.Surjective (chartExtension k m) :=
    PolynomialExtension.extend_surjective (ι := Index) (Flag.graphAlgebra (k := k) m)
      (Flag.graphAlgebra_surjective (k := k) m)
  have equations : RingHom.ker (quotientChart k m) =
      RingHom.ker (chartExtension k m) ⊔ familyChartRowIdeal k m :=
    quotientKernel_of_rows (chartExtension k m) onto r
  have ambient : RingHom.ker (chartExtension k m) = familyChartAmbientIdeal k m :=
    (PolynomialExtension.ker_extend (ι := Index) (Flag.graphAlgebra (k := k) m)).trans
      (congrArg (fun I : Ideal (MvPolynomial (Fin 15) k) =>
        I.map (MvPolynomial.map (σ := Fin 15) (C : k →+* Coeff k))) (graph_kernel k m))
  exact equations.trans (congrArg
    (fun I : Ideal (MvPolynomial (Fin 15) (Coeff k)) => I ⊔ familyChartRowIdeal k m) ambient)

theorem relativeChartKernel (m : Fin 16) :
    RingHom.ker (quotientChart k m) =
      RingHom.ker (chartPresentation (familyIdeal k).subschemeι m) :=
  (quotientChart_kernel k m).trans (familyChartPresentation_kernel k m).symm

end
end FanoThreefolds.PanelE.GenusSeven.Existence
