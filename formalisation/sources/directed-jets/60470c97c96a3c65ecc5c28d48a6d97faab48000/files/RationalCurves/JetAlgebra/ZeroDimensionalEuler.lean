import RationalCurves.JetAlgebra.TorsionDegree
import MiyaokaMori.AlgebraicGeometry.Chow.Degree.EulerCharZeroDimDegree
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! A proper integral zero-dimensional scheme over the original algebraically
closed field has Euler characteristic one. The affine/cohomology calculation
is adapted from the pinned EulerCharZeroDimDegree proof, not postulated. -/

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem zeroDimensionalIntegral_euler_one {K : Type u} [Field K] [IsAlgClosed K]
    (Z : Scheme.{u}) [Z.Over (Spec (CommRingCat.of K))] [IsIntegral Z]
    (hZ : IsProperOver K Z) (hd : topologicalKrullDim Z ≤ 0) :
    sheafEulerCharacteristic (k := K) Z (SheafOfModules.unit Z.ringCatSheaf) = 1 := by
  letI : IsProper (Z ↘ Spec (CommRingCat.of K)) := hZ
  letI : IsLocallyNoetherian Z := isLocallyNoetherian_of_isProperOver Z hZ
  letI : IsLocallyArtinian Z := IsLocallyArtinian.of_topologicalKrullDim_le_zero hd
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (Z ↘ Spec (CommRingCat.of K))
  letI : IsArtinianScheme Z := ⟨⟩
  letI : Algebra K Γ(Z,⊤) := (Z.structureRingHom (k := K)).hom.toAlgebra
  letI : IsFinite (Z ↘ Spec (CommRingCat.of K)) :=
    (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨IsIntegralHom.iff_universallyClosed_and_isAffineHom.mpr ⟨inferInstance,inferInstance⟩,
        inferInstance⟩
  have hfin : (Z.structureRingHom (k := K)).hom.Finite := by
    rw [CommRingCat.hom_comp]
    exact RingHom.Finite.comp (Z ↘ Spec (CommRingCat.of K)).finite_appTop
      (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2)
  letI : Module.Finite K Γ(Z,⊤) := hfin
  have hdim : Module.finrank K Γ(Z,⊤) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr IsAlgClosed.algebraMap_bijective_of_isIntegral
  let M : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
  have hχ : sheafEulerCharacteristic (k := K) Z M =
      (Module.finrank K (sheafCohomology Z M 0) : ℤ) := by
    unfold sheafEulerCharacteristic
    rw [finsum_eq_single _ 0]
    · simp
    · intro i hi
      have := sheafCohomology_subsingleton_of_isAffine M i (Nat.pos_of_ne_zero hi)
      simp [Module.finrank_zero_of_subsingleton]
  have hH0 : Module.finrank K (sheafCohomology Z M 0) = Module.finrank K Γ(Z,⊤) := by
    let e := sheafCohomologyZeroEquiv M
    let e' : sheafCohomology Z M 0 ≃ₗ[K] Γ(Z,⊤) :=
      { toFun := e
        invFun := e.symm
        map_add' := e.map_add
        map_smul' := fun c x => e.map_smul ((Z.structureRingHom (k := K)).hom c) x
        left_inv := e.left_inv
        right_inv := e.right_inv }
    exact e'.finrank_eq
  change sheafEulerCharacteristic (k := K) Z M = 1
  rw [hχ,hH0,hdim]
  rfl

end
end RationalCurves.JetAlgebra
