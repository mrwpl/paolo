import Negativity.FiniteMapDegreeSemanticTargetOrder
import Negativity.FiniteMapDegreeSemanticSignedLocal
import Negativity.FiniteMapDegreeSemanticUniformizerTransport

/-! Pullback of an arbitrary nonzero target rational function scales
its signed order by the local ramification index. The source curve can
be singular; only the target codimension-one stalk is a DVR. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteDominant_normalCurve_schemeOrd_pullback_eq_ramification_mul
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    [IsLocallyNoetherian C] [IsNoetherian B]
    (f : C ⟶ B)
    (hmap : f.base (genericPoint C) = genericPoint B)
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (U : B.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen (f ⁻¹ᵁ U))
    (x : f ⁻¹ᵁ U) (hx : coheight x.1 = 1)
    (hy : coheight (f x.1) = 1)
    (h : B.functionField) (hh : h ≠ 0) :
    let V := f ⁻¹ᵁ U
    let R := Γ(B, U)
    let S := Γ(C, V)
    letI : Algebra R S := (f.app U).hom.toAlgebra
    let y : U := ⟨f x.1, x.2⟩
    let p := (hU.primeIdealOf y).asIdeal
    let q := (hV.primeIdealOf x).asIdeal
    letI : q.LiesOver p := by
      constructor
      have he := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
      rw [Scheme.Hom.appLE_eq_app] at he
      simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using he.symm
    C.ord (dominantFunctionFieldHom f hmap h) x.1 =
      (q.ramificationIdx R : ℤ) * B.ord h (f x.1) := by
  let V := f ⁻¹ᵁ U
  let R := Γ(B, U)
  let S := Γ(C, V)
  letI : Algebra R S := (f.app U).hom.toAlgebra
  let y : U := ⟨f x.1, x.2⟩
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  letI : q.LiesOver p := by
    constructor
    have he := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at he
    simpa only [Ideal.under_def, RingHom.algebraMap_toAlgebra] using he.symm
  obtain ⟨π, hπmax, hπne, n, v, hdecomp⟩ :=
    normalCurve_functionField_exists_local_uniformizer_decomposition
      B hB hnormal (f x.1) hy h hh
  letI : IsDiscreteValuationRing (B.presheaf.stalk (f x.1)) :=
    normalCurve_stalk_isDVR B hB hnormal (f x.1) hy
  have hπirr : Irreducible π :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).2 hπmax
  letI := B.presheaf.algebra_section_stalk y
  let Ep := affineOpen_localizationEquivStalk B U hU y
  let t : Localization.AtPrime p := Ep.symm π
  have ht : IsLocalRing.maximalIdeal (Localization.AtPrime p) =
      Ideal.span {t} :=
    affineOpen_uniformizer_transport B U hU y π hπmax
  have htne : t ≠ 0 := by
    intro hzero
    apply hπne
    apply Ep.symm.injective
    simpa [t] using hzero
  have hsource := finiteDominant_schemeOrd_pullback_unit_uniformizer_zpow
    f hmap U hU hV x hx t ht htne v n
  have htarget := normalCurve_ord_unit_uniformizer_zpow
    B hB hnormal (f x.1) hy π hπirr v n
  change C.ord (dominantFunctionFieldHom f hmap h) x.1 =
      (q.ramificationIdx R : ℤ) * B.ord h (f x.1)
  rw [hdecomp, htarget]
  change C.ord (dominantFunctionFieldHom f hmap
    ((algebraMap (B.presheaf.stalk (f x.1)) B.functionField (v : _)) *
      (algebraMap (B.presheaf.stalk (f x.1)) B.functionField π) ^ n)) x.1 =
        (q.ramificationIdx R : ℤ) * n
  change C.ord (dominantFunctionFieldHom f hmap
    ((algebraMap (B.presheaf.stalk (f x.1)) B.functionField (v : _)) *
      (algebraMap (B.presheaf.stalk (f x.1)) B.functionField (Ep t)) ^ n)) x.1 =
        n * (q.ramificationIdx R : ℤ) at hsource
  have hEp : Ep t = π := Ep.apply_symm_apply π
  rw [hEp] at hsource
  rw [hsource]
  ring

end Negativity
