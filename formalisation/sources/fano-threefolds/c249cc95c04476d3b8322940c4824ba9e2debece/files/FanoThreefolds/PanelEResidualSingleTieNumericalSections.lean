import MMP.AlgebraicGeometry.ChowForm.FibreDegreeRank
import MMP.AlgebraicGeometry.Intersection.EulerCharacteristicNumerical
import StacksFrontier.AlgebraicGeometry.CohomologyZeroSections.Basic

open AlgebraicGeometry CategoryTheory

namespace FanoThreefolds.PanelE

/-- On the auxiliary smooth variety, two numerically equivalent divisors with vanishing
higher cohomology have the same zero-section behavior. The conclusion concerns actual
global sections. -/
theorem singleTie_sections_subsingleton_of_numericallyEquivalent
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Scheme.{0}}
    (s : S ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k s]
    (smoothS : MMP.Mori.IsSmoothScheme s) [IsLocallyNoetherian S] [IsNormal S]
    [QuasiCompact s] [IsProper s] (D D' : MMP.Mori.Divisor S)
    [D.divisorialSheaf.IsCoherent] [D'.divisorialSheaf.IsCoherent]
    (num : (MMP.Mori.Divisor.toQDivisor D).NumericallyEquivalent k s (MMP.Mori.Divisor.toQDivisor D'))
    (van : ∀ i : ℕ, 0 < i → Subsingleton (cohomologyOverField k s D.divisorialSheaf i))
    (van' : ∀ i : ℕ, 0 < i → Subsingleton (cohomologyOverField k s D'.divisorialSheaf i))
    (zero : Subsingleton Γ(D.divisorialSheaf, ⊤)) :
    Subsingleton Γ(D'.divisorialSheaf, ⊤) := by
  have h := MMP.Mori.Divisor.eulerCharacteristic_divisorialSheaf_eq_of_numericallyEquivalent
    s smoothS num
  rw [MMP.Chow.eulerCharacteristic_eq_finrank_zero_of_subsingleton s _ van,
    MMP.Chow.eulerCharacteristic_eq_finrank_zero_of_subsingleton s _ van'] at h
  letI : Subsingleton (cohomologyOverField k s D.divisorialSheaf 0) :=
    ⟨fun x y => (cohomologyOverFieldZeroEquivSections k s _).injective (zero.elim _ _)⟩
  letI := finiteDimensional_cohomologyOverField_of_isProper k s D'.divisorialSheaf 0
  have rankZero : Module.finrank k (cohomologyOverField k s D'.divisorialSheaf 0) = 0 := by
    rw [Module.finrank_zero_of_subsingleton] at h
    exact_mod_cast h.symm
  letI : Subsingleton (cohomologyOverField k s D'.divisorialSheaf 0) :=
    Module.finrank_zero_iff.mp rankZero
  exact (cohomologyOverFieldZeroEquivSections k s D'.divisorialSheaf).surjective.subsingleton

end FanoThreefolds.PanelE
