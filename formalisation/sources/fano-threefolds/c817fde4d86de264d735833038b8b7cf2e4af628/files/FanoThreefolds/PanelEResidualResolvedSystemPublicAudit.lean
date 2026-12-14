import FanoThreefolds

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
open Stacks.ProjectiveChart Stacks.HomogeneousIdeal
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open scoped TensorProduct

universe u v w

namespace FanoThreefolds.PanelE.ResolvedSystemAudit
attribute [local instance] recognitionDivisorInvertible MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] PointProjAtlas.chartAlgebra

#check @two_residual_snc_members
#check @threshold_shift_crepant
#check @completeBase_exceptional_order_of_original_germs
#check @pointBase_exists_small_marked_presentation
#check @PointProjAtlas.chartScalarExtension
#check @PointProjAtlas.smooth_iff_coefficientExtension
#check @residualSmallAmple_exists_polarized_embedding
#check @PointCover.exists_completeSectionsEquiv

example {T : Scheme.{u}} (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (p : T) (a : ℕ) :
    (a : ℕ∞) ≤ MMP.Resolution.multAt (⨆ z : Γ(L,⊤), zeroScheme T L z) p ↔
    ∀ z : Γ(L,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme T L z) p ≤
      maximalIdeal (T.presheaf.stalk p)^a :=
  completeBase_order_iff_section_germs L p a

example {F : Type u} [Field F] [IsAlgClosed F] {R : Type v} [CommRing R] [Algebra F R]
    [Algebra.FiniteType F R] (m : Ideal R) [m.IsMaximal] :
    ∃ φ : R →ₐ[F] F, RingHom.ker φ = m :=
  pointBase_rational_evaluation (k := F) m

example {k : Type u} [Field k] {T : Scheme.{u}} (s : T ⟶ Spec (.of k)) [IsProper s]
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L] (amp : Scheme.Modules.IsAmple T L) :
    ∃ (m : ℕ) (_ : 0 < m) (N : ℕ) (f : T ⟶ Proj (polyGrading k N)),
      IsClosedImmersion f ∧ f ≫ projToSpecCoeff k N = s ∧
      Nonempty (Stacks.Ample.tensorPowModule T L (m : ℤ) ≅
        (Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading k N) 1)) :=
  residualSmallAmple_exists_polarized_embedding s L amp

open PointProjAtlas in
example {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K] {n m : ℕ}
    (degs : Fin m → ℕ) (eqs : ∀ a, polyGrading E n (degs a)) :
    let J := equationsIdeal degs eqs
    let KForms : ∀ a, polyGrading K n (degs a) :=
      fun a => ⟨MvPolynomial.map (algebraMap E K) (eqs a).val,(eqs a).property.map _⟩
    let I := equationsIdeal degs KForms
    (Smooth (quotientInclusion J ≫ projToSpecCoeff E n) ↔
       Smooth (quotientInclusion I ≫ projToSpecCoeff K n)) ∧
    topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading J)) = topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading I)) :=
  ⟨smooth_iff_coefficientExtension degs eqs K, dimension_eq_coefficientExtension degs eqs K⟩

example {k : Type u} [Field k] {X : Scheme.{u}} [JacobsonSpace X] (U : X.Opens) (aff : IsAffineOpen U)
    [Algebra k Γ(X,U)] (ev : Γ(X,U) →ₐ[k] k) :
    ∃ (p : X) (h : p ∈ U), IsClosed ({p} : Set X) ∧
      (aff.primeIdealOf ⟨p,h⟩).asIdeal = RingHom.ker ev :=
  PointProjAtlas.exists_closed_point_of_affine_evaluation aff ev

open MMP.Mori Classical in
example {F : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    {T : Scheme.{u}} [T.Over (Spec (.of F))] [IsSmoothVariety F (T ↘ Spec (.of F))]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] {ι : Type v} [Fintype ι]
    (L : Divisor T) (cart : L.IsCartier) (σ : ι → L.divisorialSubmodule ⊤)
    (free : ∀ p : T, ∃ (j : ι) (nz : σ j ≠ 0), p ∉ (L.zeroDivisor (σ j) nz).supp)
    (S : Finset (MMP.Mori.PrimeDivisor T))
    (normal : DivisorWithCoeffs.IsSNC (T ↘ Spec (.of F)) (∑ P ∈ S, Finsupp.single P (1 : ℤ))) :
    ∃ (a b : ι → F)
      (ha : (∑ j, scalarsToGlobalSections F (T ↘ Spec (.of F)) (a j) • σ j) ≠ 0)
      (hb : (∑ j, scalarsToGlobalSections F (T ↘ Spec (.of F)) (b j) • σ j) ≠ 0)
      (A B : Finset (MMP.Mori.PrimeDivisor T)),
        L.zeroDivisor _ ha = ∑ P ∈ A, Finsupp.single P (1 : ℤ) ∧
        L.zeroDivisor _ hb = ∑ P ∈ B, Finsupp.single P (1 : ℤ) ∧
        Disjoint A S ∧ Disjoint B (A ∪ S) ∧
        DivisorWithCoeffs.IsSNC (T ↘ Spec (.of F)) (∑ P ∈ B ∪ (A ∪ S), Finsupp.single P (1 : ℤ)) :=
  two_residual_snc_members L cart σ free S normal


example {F : Type u} [Field F] {X Y : Scheme.{u}} (s : X ⟶ Spec (.of F)) (t : Y ⟶ Spec (.of F))
    [Stacks.Ample.IsInvertibleModule Y (Scheme.Hom.relativeDifferentialForms t 3)] (e : X ≅ Y)
    (triangle : e.hom ≫ t = s) :
    (Scheme.Modules.pullback e.hom).obj (sheafDual (Scheme.Hom.relativeDifferentialForms t 3)) ≅
      sheafDual (Scheme.Hom.relativeDifferentialForms s 3) := pointBase_anticanonicalIso s t e triangle

example {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    {X : Scheme.{u}} {Y : Scheme.{v}} {ι : Type w} [Finite ι]
    (s : X ⟶ Spec (.of F)) (t : Y ⟶ Spec (.of K)) (L : X.Modules) (M : Y.Modules)
    (U : ι → X.Opens) (V : ι → Y.Opens) (uCover : ⨆ i, U i = ⊤) (vCover : ⨆ i, V i = ⊤)
    (compare : PointCover.LocalComparison s t L M U V) :
    Nonempty ((K ⊗[F] ↑(globalSectionsOverField F s L)) ≃ₗ[K] ↑(globalSectionsOverField K t M)) := by
  obtain ⟨e, _⟩ := PointCover.exists_completeSectionsEquiv s t L M U V uCover vCover compare
  exact ⟨e⟩

end FanoThreefolds.PanelE.ResolvedSystemAudit
#print axioms FanoThreefolds.PanelE.completeBase_order_iff_section_germs
#print axioms FanoThreefolds.PanelE.completeBase_exceptional_order_of_original_germs
#print axioms FanoThreefolds.PanelE.pointBase_smallProjectiveEquations
#print axioms FanoThreefolds.PanelE.pointBase_rational_evaluation
#print axioms FanoThreefolds.PanelE.pointBase_closedPoint_standardCoordinates
#print axioms FanoThreefolds.PanelE.PointProjAtlas.map_dehom
#print axioms FanoThreefolds.PanelE.PointProjAtlas.extendForms
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartSections
#print axioms FanoThreefolds.PanelE.PointProjAtlas.sourcePresentation
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartAlgebra
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartAlgebra_overField
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartSectionsAlgEquiv
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartScalarExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartScalarExtension_one_presentation
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartCoeffMap
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartCoeffMap_presentation
#print axioms FanoThreefolds.PanelE.PointProjAtlas.chartCoeffMap_ratio
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_marked_evaluation_of_coordinates
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_closed_point_of_affine_evaluation
#print axioms FanoThreefolds.PanelE.pointBase_exists_small_marked_presentation
#print axioms FanoThreefolds.PanelE.PointProjAtlas.smooth_iff_standardCharts
#print axioms FanoThreefolds.PanelE.PointProjAtlas.smooth_iff_coefficientExtension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.dimension_eq_standardCharts
#print axioms FanoThreefolds.PanelE.PointProjAtlas.dimension_eq_coefficientExtension
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplane
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplane_invertible
#print axioms FanoThreefolds.PanelE.smallAmpleHyperplane_ample
#print axioms FanoThreefolds.PanelE.smallAmple_of_hyperplanePower
#print axioms FanoThreefolds.PanelE.residualSmallAmple_exists_polarized_embedding
#print axioms FanoThreefolds.PanelE.PointCover.affineThreeFormsBaseChange
#print axioms FanoThreefolds.PanelE.PointCover.affineThreeFormsBaseChange_one_d
#print axioms FanoThreefolds.PanelE.PointCover.exists_affineAnticanonicalEquiv
#print axioms FanoThreefolds.PanelE.PointCover.Sec
#print axioms FanoThreefolds.PanelE.PointCover.LocalComparison
#print axioms FanoThreefolds.PanelE.PointCover.exists_completeSectionsEquiv
#print axioms FanoThreefolds.PanelE.PointProjAtlas.etaleThreeForms
#print axioms FanoThreefolds.PanelE.PointProjAtlas.etaleThreeForms_one_d
#print axioms FanoThreefolds.PanelE.PointProjAtlas.extendFunctional
#print axioms FanoThreefolds.PanelE.PointProjAtlas.extendFunctional_one
#print axioms FanoThreefolds.PanelE.PointProjAtlas.functional_ext_of_one
#print axioms FanoThreefolds.PanelE.PointProjAtlas.exists_functionals_field_extension
#print axioms FanoThreefolds.PanelE.PointProjAtlas.functional_restriction_square
#print axioms FanoThreefolds.PanelE.two_residual_snc_members
#print axioms FanoThreefolds.PanelE.threshold_shift_crepant
#print axioms FanoThreefolds.PanelE.pointBase_anticanonicalIso
#print axioms FanoThreefolds.PanelE.thresholdResidualMap
#print axioms FanoThreefolds.PanelE.thresholdResidualMap_field_smul
#print axioms FanoThreefolds.PanelE.thresholdResidualMap_zeroDivisor
#print axioms FanoThreefolds.PanelE.pointBase_chartPresentation_comp
#print axioms FanoThreefolds.PanelE.pointBase_image_chart_evaluation
#print axioms FanoThreefolds.PanelE.pointBase_exists_small_field_of_equations
#print axioms FanoThreefolds.PanelE.pointBase_map_homogeneous_iff
#print axioms FanoThreefolds.PanelE.pointBase_map_eval_zero_iff
#print axioms FanoThreefolds.PanelE.threshold_two_member_coefficients
