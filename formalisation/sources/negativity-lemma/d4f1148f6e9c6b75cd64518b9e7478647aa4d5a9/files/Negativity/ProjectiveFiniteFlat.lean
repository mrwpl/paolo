import Negativity.ProjectiveFiniteChart
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! Flatness and common rank of finite dominant curve maps to the projective line. -/

noncomputable section

open AlgebraicGeometry

namespace Negativity

universe u

private local instance {k : Type u} [Field k] : GradedAlgebra (standardGrading k) :=
  MvPolynomial.gradedAlgebra

private local instance (k : Type u) [Field k] : IsIntegral (projectiveLine k) :=
  projectiveLine_isIntegral k

private theorem X_mem_one {k : Type u} [Field k] (i : Fin 2) :
    (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ standardGrading k 1 := by
  rw [standardGrading, MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact Submodule.subset_span ⟨i, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite dominant map from an integral curve to the standard projective
line is flat: each of the two affine target-chart algebras is torsion-free
over its polynomial PID. -/
theorem finiteDominant_projectiveLine_flat
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k)) : Flat f := by
  let U : Fin 2 → (projectiveLine k).Opens := fun i =>
    Proj.basicOpen (standardGrading k) (MvPolynomial.X i)
  haveI : HasRingHomProperty @Flat RingHom.Flat := inferInstance
  haveI : IsZariskiLocalAtTarget @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @Flat) U
    (projectiveLine_basicOpen_cover (k := k))]
  intro i
  have htarget : IsAffine (U i).toScheme :=
    Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
      (X_mem_one i) (by decide)
  have hsource : IsAffine (f ⁻¹ᵁ U i).toScheme :=
    finiteMap_projectiveChart_preimage_affine f i
  letI : IsAffine (U i).toScheme := htarget
  letI : IsAffine (f ⁻¹ᵁ U i).toScheme := hsource
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat)]
  rw [morphismRestrict_appTop, CommRingCat.hom_comp,
    RingHom.Flat.respectsIso.cancel_right_isIso]
  change (f.app ((U i).ι ''ᵁ ⊤)).hom.Flat
  rw [(U i).ι_image_top]
  exact finiteDominant_projectiveChart_flat_app f hmap i

/-- The two polynomial affine charts also give a finite Noetherian affine
cover of the actual projective line. -/
theorem projectiveLine_isNoetherian (k : Type u) [Field k] :
    IsNoetherian (projectiveLine k) := by
  let S : Fin 2 → (projectiveLine k).affineOpens := fun i =>
    ⟨Proj.basicOpen (standardGrading k) (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen (standardGrading k) (MvPolynomial.X i)
        (X_mem_one i) (by decide)⟩
  apply (isNoetherian_iff_of_finite_iSup_eq_top
    (S := S) (by simpa [S] using projectiveLine_basicOpen_cover (k := k))).mpr
  intro i
  fin_cases i
  · exact isNoetherianRing_of_ringEquiv (Polynomial k)
      (firstProjectiveChartSectionRingEquiv k).symm
  · exact isNoetherianRing_of_ringEquiv (Polynomial k)
      (secondProjectiveChartSectionRingEquiv k).symm

theorem finiteMap_projectiveLine_locallyFinitePresentation
    {k : Type u} [Field k] {C : Scheme.{u}}
    (f : C ⟶ projectiveLine k) [IsFinite f] :
    LocallyOfFinitePresentation f := by
  letI : IsNoetherian (projectiveLine k) := projectiveLine_isNoetherian k
  infer_instance

/-- The geometric rank of a finite dominant integral-curve map to the
projective line is constant on all target points. -/
theorem finiteDominant_projectiveLine_finrank_const
    {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    (f : C ⟶ projectiveLine k) [IsFinite f]
    (hmap : f.base (genericPoint C) = genericPoint (projectiveLine k))
    (x y : projectiveLine k) : f.finrank x = f.finrank y := by
  letI : Flat f := finiteDominant_projectiveLine_flat f hmap
  letI : LocallyOfFinitePresentation f :=
    finiteMap_projectiveLine_locallyFinitePresentation f
  exact f.isLocallyConstant_finrank.apply_eq_of_isPreconnected
    isPreconnected_univ (by trivial) (by trivial)

end Negativity
