import Negativity.NormalizationFiniteBranchFiber
import Negativity.NormalizationFiniteGenericBirational

/-! An affine chart of the intrinsic normalization identifies its points over
a curve point with primes of its affine section ring over that point. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

/-- The fiber points of the intrinsic normalization in a chosen affine chart
correspond to the primes of its section ring lying over the chart prime. -/
def normalizationFiberChartEquiv
    (C : Scheme.{u}) [IsIntegral C] [QuasiSeparatedSpace C]
    (U : C.Opens) (hU : IsAffineOpen U)
    (x : U) :
    let f := normalizeMap C
    let V := f ⁻¹ᵁ U
    {y : V // f y.1 = x.1} ≃
      {q : PrimeSpectrum Γ(normalizeScheme C, V) //
        PrimeSpectrum.comap (f.app U).hom q = hU.primeIdealOf x} := by
  let g := genericToScheme C
  let N := g.normalization
  let f := g.fromNormalization
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let eV : V ≃ PrimeSpectrum Γ(N, V) :=
    Equiv.ofBijective hV.primeIdealOf (by
      change Function.Bijective hV.isoSpec.hom.base
      exact ConcreteCategory.bijective_of_isIso _)
  apply Equiv.subtypeEquiv eV
  intro y
  have hnat := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV
    (le_refl V) y.2
  have hnat' : PrimeSpectrum.comap (f.app U).hom (hV.primeIdealOf y) =
      hU.primeIdealOf ⟨f y.1, y.2⟩ := by
    dsimp only [V] at hnat
    simp only [Scheme.Hom.appLE_eq_app] at hnat
    convert hnat using 1
    congr 1
  change f y.1 = x.1 ↔
    PrimeSpectrum.comap (f.app U).hom (hV.primeIdealOf y) = hU.primeIdealOf x
  rw [hnat']
  constructor
  · intro hxy
    congr 1
    exact Subtype.ext hxy
  · intro hq
    have hinj : Function.Injective hU.primeIdealOf := by
      change Function.Injective hU.isoSpec.hom.base
      exact (ConcreteCategory.bijective_of_isIso _).1
    have hsub : (⟨f y.1, y.2⟩ : U) = x := hinj hq
    exact congrArg Subtype.val hsub

end Negativity
