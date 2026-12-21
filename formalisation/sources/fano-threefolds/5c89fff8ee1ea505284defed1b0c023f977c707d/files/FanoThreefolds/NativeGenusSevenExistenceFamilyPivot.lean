import FanoThreefolds.NativeGenusSevenExistenceAmbientPivot
import FanoThreefolds.NativeGenusSevenExistenceFibres
import FanoThreefolds.NativeGenusSevenExistencePivotKernel

open AlgebraicGeometry MvPolynomial Stacks.ProjectiveChart
universe u

namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

variable (k : Type u) [Field k]

abbrev familyChartAmbientIdeal (m : Fin 16) : Ideal (MvPolynomial (Fin 15) (Coeff k)) :=
  (ambientChartIdeal k m).map (MvPolynomial.map (C : k →+* Coeff k))

abbrev familyChartRowIdeal (m : Fin 16) : Ideal (MvPolynomial (Fin 15) (Coeff k)) :=
  Ideal.span (Set.range fun i : Fin 7 => dehomCoeff (Coeff k) m (universalForm k i).val)

/-- On the original pivot open the universal section has the ten Cartan equations and
the seven actual coefficient rows as its scheme-theoretic ideal. -/
theorem familyChartPresentation_kernel (m : Fin 16) :
    RingHom.ker (chartPresentation (R := Coeff k) (n := 15) (familyIdeal k).subschemeι m) =
      familyChartAmbientIdeal k m ⊔ familyChartRowIdeal k m := by
  let D := spinorOver (C : k →+* Coeff k)
  let E := ⨆ i : Fin 7, ringFormIdeal (Coeff k) 1 (universalForm k i)
  let U := pivotOpen (Coeff k) m
  let e := sectionsChartEquiv (Coeff k) m
  have hD : D.ideal U = (familyChartAmbientIdeal k m).map e.toRingHom :=
    relativeAmbient_pivot k m
  have hE : E.ideal U = (familyChartRowIdeal k m).map e.toRingHom :=
    forms_pivot (Coeff k) (fun _ : Fin 7 => 1) (universalForm k) m
  change RingHom.ker (((D ⊔ E).subschemeι.app U.1).hom.comp e.toRingHom) = _
  exact pivotKernel_of_sup U e D E (familyChartAmbientIdeal k m) (familyChartRowIdeal k m) hD hE

end
end FanoThreefolds.PanelE.GenusSeven.Existence
