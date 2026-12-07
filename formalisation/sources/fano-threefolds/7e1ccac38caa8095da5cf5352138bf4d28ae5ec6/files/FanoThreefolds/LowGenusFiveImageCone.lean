import FanoThreefolds.LowGenusCenteredQuadrics
import FanoThreefolds.LowGenusHomogeneousRelation
import FanoThreefolds.LowGenusCenteredPresentation
import FanoThreefolds.LowGenusSmoothAffinePoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.QuadricNet
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem dimension_of_projective_chart {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion i]
    (j : Fin 7) [Nonempty (subschemeChart i j)] (dim : topologicalKrullDim Y = 3) :
    ringKrullDim Γ(Y,subschemeChart i j) = 3 := by
  let U := subschemeChart i j
  let aff := isAffineOpen_subschemeChart i j
  obtain ⟨y⟩ := ‹Nonempty (subschemeChart i j)›
  have dU := topologicalKrullDim_eq_of_isOpen k Y (i ≫ projToSpecCoeff k 6)
    (U : Set Y) U.isOpen ⟨y.val,y.property⟩
  have dA : topologicalKrullDim (U : Set Y) = ringKrullDim Γ(Y,U) := by
    calc
      topologicalKrullDim (U : Set Y) = topologicalKrullDim (Spec Γ(Y,U)) :=
        IsHomeomorph.topologicalKrullDim_eq _ aff.isoSpec.hom.homeomorph.isHomeomorph
      _ = ringKrullDim Γ(Y,U) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  exact (dU.trans dA).symm.trans dim

set_option maxHeartbeats 800000 in
/-- A nondegenerate integral projective threefold in P⁶ cut by six independent
quadrics admits a nonzero equation which is a sum of two products of linear
forms. The smooth point used is constructed on the original affine image. -/
theorem six_quadrics_force_lowRank {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion i] (dim : topologicalKrullDim Y = 3)
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k 6) 1)))
    (F : Fin 6 → polyGrading k 6 2) (ind : LinearIndependent k F)
    (eqs : ∀ a, PanelG.RegularCut.equationIdeal (F a) ≤ i.ker) :
    ∃ Q : polyGrading k 6 2, Q.val ≠ 0 ∧ PanelG.RegularCut.equationIdeal Q ≤ i.ker ∧
      ∃ l : Fin 4 → polyGrading k 6 1, Q.val = (l 0).val * (l 1).val + (l 2).val * (l 3).val := by
  classical
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (i ≫ projToSpecCoeff k 6)
  let y := genericPoint Y
  have covered : y ∈ ⨆ j, subschemeChart i j := by rw [iSup_subschemeChart_eq_top]; trivial
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp covered
  letI : Nonempty (subschemeChart i j) := ⟨⟨y,hj⟩⟩
  let A : Type u := Γ(Y,subschemeChart i j)
  letI : Algebra k A := (projectionChartCoefficients (i ≫ projToSpecCoeff k 6) (subschemeChart i j)).hom.toAlgebra
  let φ₀ : MvPolynomial (Fin 6) k →ₐ[k] A := aeval (centeredImageCoords i j (0 : Fin 6 → k))
  have surj₀ : Function.Surjective φ₀ := (AlgHom.range_eq_top φ₀).mp
    ((MvPolynomial.aeval_range _).trans (centeredImageCoords_generate i j _))
  letI : Algebra.FiniteType k A := Algebra.FiniteType.of_surjective φ₀ surj₀
  have dimA : ringKrullDim A = 3 := dimension_of_projective_chart i j dim
  obtain ⟨m,hm,⟨e⟩,jets⟩ := exists_rational_point_four_jets k A dimA
  letI : m.IsMaximal := hm
  let ε : A →ₐ[k] k := e.toAlgHom.comp (Ideal.Quotient.mkₐ k m)
  have em : RingHom.ker ε = m := by
    ext a
    change e (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
    rw [← e.map_zero]
    exact e.injective.eq_iff.trans Ideal.Quotient.eq_zero_iff_mem
  let c (b : Fin 6) := ε (chartPresentation i j (X b))
  let x := centeredImageCoords i j c
  let φ : MvPolynomial (Fin 6) k →ₐ[k] A := aeval x
  let p := RingHom.ker φ
  letI : p.IsPrime := RingHom.ker_isPrime _
  have zero (b : Fin 6) : ε (x b) = 0 := by
    change ε (chartPresentation i j (X b) - algebraMap k A (c b)) = 0
    rw [map_sub,ε.commutes,Algebra.algebraMap_self_apply]
    exact sub_self _
  obtain ⟨surj,center,atZero⟩ := centered_presentation_point x (centeredImageCoords_generate i j c) ε zero
  rw [em] at center
  have rank := chart_linear_part_rank φ surj m center atZero (Localization.AtPrime m) jets
  have height := chart_kernel_height φ surj dimA
  let polys (a : Fin 6) := translate c (dehomCoeff k j (F a).val)
  have rel (a : Fin 6) : polys a ∈ p := by
    change aeval (centeredImageCoords i j c) (translate c (dehomCoeff k j (F a).val)) = 0
    rw [centered_eval_translate]
    exact (equationIdeal_le_iff_chart i j (F a)).mp (eqs a)
  obtain ⟨Q,nz,van,l,pair⟩ := exists_lowRank_relation_of_six_affine_quadrics p height.le
    (centered_presentation_no_linear x (centeredImageCoords_independent i j nd c) atZero)
    atZero rank polys (translatedDehom_independent j c 2 F ind) rel (fun a => translatedDehom_degree j c 2 (F a))
  exact lift_centered_lowRank i j c Q nz van l pair

end FanoThreefolds.PanelE.QuadricNet
