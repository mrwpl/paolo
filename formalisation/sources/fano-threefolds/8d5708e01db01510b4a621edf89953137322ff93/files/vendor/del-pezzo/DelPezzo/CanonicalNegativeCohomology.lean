import DelPezzo.CanonicalNegativeProposal
import DelPezzo.RationalityReduction
import MMP.AlgebraicGeometry.Positivity.BaseLocusSum
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtensionGeneral
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open scoped Stacks.SmallDerivedModel

universe u

namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] (A : CastelnuovoSurface k)

/-- The given intrinsic bicanonical vanishing for the actual sections of O(K+K). -/
theorem twiceCanonicalSections_subsingleton (K : Divisor A.X) (hK : A.IsCanonical K) :
    Subsingleton (A.divisorSections (K + K)) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  obtain ⟨e⟩ := bicanonicalBundle_iso_divisorialSheaf A.s hsm (K := K) hK
    (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K)
  exact (sections_subsingleton_iff_of_iso e).1 A.p2

/-- A nonzero canonical section on an integral surface would have a nonzero square. -/
theorem canonicalSections_subsingleton (K : Divisor A.X) (hK : A.IsCanonical K) :
    Subsingleton (A.divisorSections K) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : Subsingleton ((K + K).divisorialSubmodule ⊤) := A.twiceCanonicalSections_subsingleton K hK
  have hz (σ : K.divisorialSubmodule ⊤) : σ = 0 := by
    by_contra hσ
    exact MMP.Positivity.Divisor.sectionMul_ne_zero hσ hσ (Subsingleton.elim _ _)
  change Subsingleton (K.divisorialSubmodule ⊤)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- Serre duality gives actual H²(O(D)) vanishing when O(K−D) has no sections. -/
theorem divisorial_h2_subsingleton (K : Divisor A.X) (hK : A.IsCanonical K) (D : Divisor A.X)
    (hv : Subsingleton (A.divisorSections (K - D))) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI : Smooth A.s := A.surface.2.1
    letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
    letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
    Subsingleton (cohomologyOverField k A.s D.divisorialSheaf 2) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := ((MMP.Mori.isProjectiveVariety_iff k A.s).1 A.surface.1).1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  have hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
  have hKc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm K
  letI := hDc.neg.isInvertibleModule_divisorialSheaf
  let eD : D.divisorialSheaf ≅ Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf
      (-D).divisorialSheaf :=
    Stacks.SheafOfModules.Invertible.tensorInverseIsoDualSheaf A.X.presheaf A.X.ringCatSheaf.2
      (-D).divisorialSheaf D.divisorialSheaf (hDc.neg.divisorialSheafTensorIso hDc ≪≫
        eqToIso (congrArg MMP.Mori.Divisor.divisorialSheaf (neg_add_cancel D)) ≪≫
        MMP.Mori.Divisor.divisorialSheafZeroIso)
  obtain ⟨eK⟩ := canonicalDivisor_global_iso A.s hsm (K := K) hK
  let eω : Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials A.s) 2 ≅
      K.divisorialSheaf := eK.symm
  let T := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} A.X.toRingedSpace.sheaf
  let eKD : (T.obj (Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials A.s) 2)).obj
      (-D).divisorialSheaf ≅ (K - D).divisorialSheaf :=
    (T.mapIso eω).app _ ≪≫ hKc.divisorialSheafTensorIso hDc.neg ≪≫
      eqToIso (congrArg MMP.Mori.Divisor.divisorialSheaf (sub_eq_add_neg K D).symm)
  have h0 := (cohomology_zero_subsingleton_iff_sections A.s (K - D).divisorialSheaf).2 hv
  have hRD := (cohomology_subsingleton_iff_derived A.s (K - D).divisorialSheaf 0).1 h0
  have hω := (derived_cohomology_subsingleton_iff_of_iso A.s eKD 0).2 hRD
  have hdual := (MMP.Mori.subsingleton_dual_iff_subsingleton_exteriorPower_tensor
    A.s hsm 2 A.surface.2.2 (-D).divisorialSheaf 2).2 hω
  exact (cohomology_subsingleton_iff_derived A.s D.divisorialSheaf 2).2
    ((derived_cohomology_subsingleton_iff_of_iso A.s eD 2).2 hdual)

/-- Global constants, q = 0, p_g = 0 and vanishing above the dimension give χ(O) = 1. -/
theorem euler_structure_eq_one [IsAlgClosed k] (K : Divisor A.X) (hK : A.IsCanonical K) :
    letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
    letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
    eulerCharacteristic k A.s (SheafOfModules.unit A.X.ringCatSheaf) = 1 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : IsIntegral A.X := A.surface.1.toIsVariety.toIsIntegral
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k A.s
  have h2D := A.divisorial_h2_subsingleton K hK 0 (by
    simpa only [sub_zero] using A.canonicalSections_subsingleton K hK)
  have h2 := (cohomologyOverFieldIso k A.s
    (MMP.Mori.Divisor.divisorialSheafZeroIso (X := A.X)) 2).toLinearEquiv.toEquiv.subsingleton_congr.1 h2D
  apply structureSheaf_euler_eq_one A.s
  intro i hi
  rcases lt_trichotomy i 2 with hlt | rfl | hgt
  · have heq : i = 1 := by omega
    subst i
    exact A.h1
  · exact h2
  · exact ModuleCat.subsingleton_of_isZero (isZero_cohomologyOverField_of_topologicalKrullDim_le'
      k A.s _ (d := 2) A.surface.2.2.le hgt)

/-- Finiteness for the actual global sections with scalars restricted to k. -/
theorem finiteDimensional_divisorSections (D : Divisor A.X) :
    FiniteDimensional k (A.divisorSections D) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.X D.divisorialSheaf
  letI := finiteDimensional_cohomologyOverField_of_isProper k A.s D.divisorialSheaf 0
  exact (cohomologyOverFieldZeroIsoSections k A.s D.divisorialSheaf).toLinearEquiv.finiteDimensional

/-- If O(K−D) has no sections, χ(O(D)) is at most the dimension of the sections of O(D). -/
theorem divisorEuler_le_sections_of_complement (K : Divisor A.X) (hK : A.IsCanonical K)
    (D : Divisor A.X) (hv : Subsingleton (A.divisorSections (K - D))) :
    A.divisorEuler D ≤ (Module.finrank k (A.divisorSections D) : ℤ) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  have hsm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D).isInvertibleModule_divisorialSheaf
  letI := Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isInvertible A.X D.divisorialSheaf
  have h2 := A.divisorial_h2_subsingleton K hK D hv
  calc
    A.divisorEuler D ≤ (Module.finrank k (cohomologyOverField k A.s D.divisorialSheaf 0) : ℤ) :=
      eulerCharacteristic_le_finrank_cohomologyOverField_zero k A.s D.divisorialSheaf (by
        intro i hi
        rcases eq_or_lt_of_le hi with rfl | hgt
        · exact @ModuleCat.isZero_of_subsingleton _ _ _ h2
        · exact isZero_cohomologyOverField_of_topologicalKrullDim_le'
            k A.s D.divisorialSheaf (d := 2) A.surface.2.2.le hgt)
    _ = _ := by
      exact_mod_cast (cohomologyOverFieldZeroIsoSections k A.s D.divisorialSheaf).toLinearEquiv.finrank_eq

/-- For D = −K the complementary section space is precisely the bicanonical one. -/
theorem anticanonical_euler_le_sections (K : Divisor A.X) (hK : A.IsCanonical K) :
    A.divisorEuler (-K) ≤ (Module.finrank k (A.divisorSections (-K)) : ℤ) := by
  apply A.divisorEuler_le_sections_of_complement K hK (-K)
  simpa only [sub_neg_eq_add] using A.twiceCanonicalSections_subsingleton K hK

/-- For effective D, sections of O(K−D) include into those of O(K), which vanish. -/
theorem effective_euler_le_sections (K : Divisor A.X) (hK : A.IsCanonical K)
    (D : Divisor A.X) (hD : 0 ≤ D) :
    A.divisorEuler D ≤ (Module.finrank k (A.divisorSections D) : ℤ) := by
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : Smooth A.s := A.surface.2.1
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular A.X (isRegular_of_smooth_over_field A.s)
  letI : Subsingleton (K.divisorialSubmodule ⊤) := A.canonicalSections_subsingleton K hK
  apply A.divisorEuler_le_sections_of_complement K hK D
  exact (Submodule.inclusion_injective
    (MMP.Mori.Divisor.divisorialSubmodule_mono (sub_le_self K hD) ⊤)).subsingleton

end DelPezzo.CastelnuovoSurface
