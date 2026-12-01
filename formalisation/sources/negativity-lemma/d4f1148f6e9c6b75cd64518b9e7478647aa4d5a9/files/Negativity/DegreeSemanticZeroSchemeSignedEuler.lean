import Negativity.DegreeSemanticZeroSchemeSignedWeilDegree
import Negativity.DegreeEulerTensorDifference
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.AlgebraicGeometry.TensorSheafSpellingIso.Basic

/-! Compare Euler degree and meromorphic weighted degree through a genuine
tensor decomposition by effective Cartier sheaves. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace MonoidalCategory

namespace Negativity

attribute [local instance] Stacks.SheafInternalHom.schemeMonoidalCategory
  AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule

universe u

private def canonicalMeromorphicSection
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    MeromorphicSection C.sheaf (Stacks.Divisors.modulesInvertibleSheaf E) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  exact meromorphicSectionOfConstantGenericStalk C L
    (L.presheaf.germ ⊤ (genericPoint C) trivial
      (Stacks.Divisors.canonicalSection E))

private theorem canonicalMeromorphicSection_regular
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    IsRegularMeromorphicSection C.sheaf
      (Stacks.Divisors.modulesInvertibleSheaf E)
      (canonicalMeromorphicSection E) := by
  let L := Stacks.Divisors.modulesInvertibleSheaf E
  letI : L.IsQuasicoherent := isQuasicoherent_of_isInvertible L
  change IsRegularMeromorphicSection C.sheaf L
    (meromorphicSectionOfConstantGenericStalk C L
      (L.presheaf.germ ⊤ (genericPoint C) trivial
        (Stacks.Divisors.canonicalSection E)))
  exact isRegularMeromorphicSection_meromorphicSectionOfConstantGenericStalk C L
    (effectiveCartier_canonicalSection_genericFrame_injective E)

private theorem canonicalMeromorphicSection_qWeil
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (E : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E] :
    meromorphicQWeil (Stacks.Divisors.modulesInvertibleSheaf E)
      (canonicalMeromorphicSection E)
      (canonicalMeromorphicSection_regular E) =
        effectiveCartier_canonicalQWeil E := by
  rfl

/-- For a genuine tensor decomposition of an invertible module by two
effective Cartier sheaves, Euler degree equals the weighted degree of any
regular meromorphic section. -/
theorem invertibleCurveDegree_eq_meromorphicQWeilDegree_of_effectiveTensor
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (L : C.Modules) [Stacks.Ample.IsInvertibleModule C L]
    (E E' : C.IdealSheafData)
    [Stacks.Divisors.IsEffectiveCartierDivisor E]
    [Stacks.Divisors.IsEffectiveCartierDivisor E']
    (e : (L ⊗ Stacks.Divisors.invertibleSheaf' E' : C.Modules) ≅
      Stacks.Divisors.invertibleSheaf' E)
    (s : MeromorphicSection C.sheaf L)
    (hs : IsRegularMeromorphicSection C.sheaf L s) :
    ((@invertibleCurveDegree k _ C sC _
      (properIntegralCurve_topologicalKrullDim_le_one sC hC) L inferInstance : ℤ) : ℚ) =
      curveWeilDegree sC (meromorphicQWeil L s hs) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible
      C.sheaf.obj C.ringCatSheaf.property L :=
    AlgebraicGeometry.InvertibleSheafGeneral.isInvertible_of_isInvertibleModule L
  let hDim := properIntegralCurve_topologicalKrullDim_le_one sC hC
  letI : Algebra k Γ(E.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (E.subschemeι ≫ sC).appTop).hom.toAlgebra
  letI : Algebra k Γ(E'.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (E'.subschemeι ≫ sC).appTop).hom.toAlgebra
  have hdiff := invertibleCurveDegree_eq_effectiveCartier_difference
    sC hDim L E E' e
  let t := canonicalMeromorphicSection E'
  let v := canonicalMeromorphicSection E
  let ht := canonicalMeromorphicSection_regular E'
  let hv := canonicalMeromorphicSection_regular E
  let e' : Scheme.Modules.tensorObj L
      (Stacks.Divisors.modulesInvertibleSheaf E') ≅
        Stacks.Divisors.modulesInvertibleSheaf E :=
    (Stacks.TensorSheafSpellingIso.monoidalTensorIso C L
      (Stacks.Divisors.modulesInvertibleSheaf E')).symm ≪≫ e
  have hsigned := signed_meromorphicCurveWeilDegree_of_tensorIso
    sC hC L (Stacks.Divisors.modulesInvertibleSheaf E')
      (Stacks.Divisors.modulesInvertibleSheaf E) e' s t v hs ht hv
  rw [canonicalMeromorphicSection_qWeil E',
    canonicalMeromorphicSection_qWeil E] at hsigned
  have hE : ((Module.finrank k Γ(E.subscheme, ⊤) : ℤ) : ℚ) =
      curveWeilDegree sC (effectiveCartier_canonicalQWeil E) := by
    rw [← invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections
      k sC hDim E]
    exact effectiveCartier_eulerDegree_eq_canonicalMeromorphicWeilDegree sC hC E
  have hE' : ((Module.finrank k Γ(E'.subscheme, ⊤) : ℤ) : ℚ) =
      curveWeilDegree sC (effectiveCartier_canonicalQWeil E') := by
    rw [← invertibleCurveDegree_invertibleSheaf_eq_finrank_globalSections
      k sC hDim E']
    exact effectiveCartier_eulerDegree_eq_canonicalMeromorphicWeilDegree sC hC E'
  have hdiffQ := congrArg (fun z : ℤ => (z : ℚ)) hdiff
  push_cast at hdiffQ
  simp only [Int.cast_natCast] at hE hE'
  rw [hE, hE'] at hdiffQ
  linarith

end Negativity
