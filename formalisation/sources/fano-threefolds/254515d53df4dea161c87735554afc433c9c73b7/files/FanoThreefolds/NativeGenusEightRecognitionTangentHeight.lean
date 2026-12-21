import FanoThreefolds.NativeGenusBoundQuadricComponent
import FanoThreefolds.NativeGenusBoundImageDegree

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)
open FanoThreefolds.PanelE.QuadricNet (equationIdeal_le_iff_chart)

universe u
namespace FanoThreefolds.PanelE.GenusEightRecognition
open LowGenus GenusBound GenusBound.Projection

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff


variable {k : Type u} [Field k] {S : Scheme.{u}}

set_option maxHeartbeats 620000 in
/-- The projective image has dimension three for a big generated system.
On a nonempty affine chart its normalized cone has height three, one
larger than the homogeneous prime. The source need not embed. -/
theorem tangent_height [IsIntegral S]
    (f : S ⟶ AlgebraicGeometry.Proj (polyGrading k 5)) [IsProper f]
    (dim : topologicalKrullDim f.image = 3)
    (nd : Function.Injective (pullbackSectionTop f (twistingSheaf (polyGrading k 5) 1))) :
    (f (genericPoint S)).asHomogeneousIdeal.toIdeal.height ≤ 2 := by
  classical
  let Y := f.image
  letI : IsIntegral Y := Stacks.Chow.isIntegral_image f
  let j := f.imageι
  have gen : j (genericPoint Y) = f (genericPoint S) := by
    calc
      _ = j (f.toImage (genericPoint S)) :=
        congrArg (fun z : Y => j z) (map_genericPoint_of_isDominant f.toImage).symm
      _ = (f.toImage ≫ f.imageι) (genericPoint S) := by rw [Scheme.Hom.comp_apply]
      _ = _ := by rw [f.toImage_imageι]
  rw [← gen]
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (j ≫ projToSpecCoeff k 5)
  let η := j (genericPoint Y)
  let P := η.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := η.isPrime
  have covered : genericPoint Y ∈ ⨆ i, subschemeChart j i := by
    rw [iSup_subschemeChart_eq_top]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp covered
  letI : Nonempty (subschemeChart j i) := ⟨⟨genericPoint Y,hi⟩⟩
  let A : Type u := Γ(Y,subschemeChart j i)
  letI : Algebra k A :=
    (projectionChartCoefficients (j ≫ projToSpecCoeff k 5) (subschemeChart j i)).hom.toAlgebra
  let τ : MvPolynomial (Fin 6) k →+* A := (chartPresentation j i).comp (dehomCoeff k i)
  have scalar (r : k) : τ (C r) = algebraMap k A r := chart_scalar j i r
  let φ : MvPolynomial (Fin 6) k →ₐ[k] A := { τ with commutes' := scalar }
  have onto : Function.Surjective φ :=
    (chartPresentation_surjective j i).comp (dehom_surjective k i)
  have unit : φ (X i) = 1 :=
    (congrArg (chartPresentation j i) (dehomCoeff_X_self k i)).trans (map_one (chartPresentation j i))
  let R := RingHom.ker φ
  letI : R.IsPrime := RingHom.ker_isPrime φ
  have strict : P < R := by
    apply lt_of_le_not_ge
    · intro a ha
      rw [← MvPolynomial.sum_homogeneousComponent a]
      apply Ideal.sum_mem
      intro d _
      let F : polyGrading k 5 d := ⟨homogeneousComponent d a,homogeneousComponent_mem d a⟩
      have hf : F.val ∈ P := homogeneousComponent_mem_of_mem η.asHomogeneousIdeal.isHomogeneous ha d
      exact RingHom.mem_ker.mpr (show φ F.val = 0 from
        (equationIdeal_le_iff_chart j i F).mp (equation_of_generic j d F hf))
    · intro le
      have r : X i - 1 ∈ R := RingHom.mem_ker.mpr (by rw [map_sub,unit,map_one,sub_self])
      have deg : (X i - 1 : MvPolynomial (Fin 6) k).totalDegree ≤ 1 := by
        apply (totalDegree_sub _ _).trans
        simp
      have mem : X i - 1 ∈ (j (genericPoint Y)).asHomogeneousIdeal := le r
      rw [gen] at mem
      have eq := lowDegree_zero_of_mem_genericPrime f nd _ mem deg
      have h := congrArg (constantCoeff : MvPolynomial (Fin 6) k →+* k) eq
      simpa using h
  have chart : R.height + (3 : ℕ∞) = 6 :=
    chart_height_add_dimension (d := 3) φ onto (dimension_of_projective_chart j i dim)
  have bound := Ideal.height_add_one_le_of_lt_of_isPrime strict
  change P.height ≤ 2
  apply (ENat.add_le_add_iff_right (by simp : (4 : ℕ∞) ≠ ⊤)).mp
  calc
    P.height + 4 = P.height + 1 + 3 := by rw [add_assoc] <;> rfl
    _ ≤ R.height + 3 := add_le_add bound le_rfl
    _ = 6 := chart
    _ = 2 + 4 := by norm_num

end FanoThreefolds.PanelE.GenusEightRecognition
