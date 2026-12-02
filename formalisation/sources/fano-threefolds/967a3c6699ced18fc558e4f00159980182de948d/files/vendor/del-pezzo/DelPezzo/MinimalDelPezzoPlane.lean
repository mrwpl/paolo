import DelPezzo.MinimalDelPezzoLinearSystem
import DelPezzo.MinimalDelPezzoIsomorphism
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace DelPezzo

/-- The polynomial projective plane with its coefficient structure morphism is
a smooth projective integral surface over the ground field. -/
theorem polynomialPlane_isSmoothProjectiveIntegralSurface (k : Type u) [Field k] :
    IsSmoothProjectiveIntegralSurface (projToSpecCoeff k 2) := by
  let S := Spec (.of k)
  let P := AlgebraicGeometry.Proj (polyGrading k 2)
  let p := projToSpecCoeff k 2
  let m := (polynomialComparison k 2).iso
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2
  letI : AlgebraicGeometry.IsVariety k p := {}
  have hbase : m.hom ≫ p = (projectiveSpaceOver 2 S ↘ S) := (polynomialComparison k 2).toBase
  have hprojective : AlgebraicGeometry.IsProjectiveVariety k p :=
    (AlgebraicGeometry.isProjectiveVariety_iff k p).2 ⟨inferInstance,
      ⟨2, m.inv, inferInstance, (congrArg (m.inv ≫ ·) hbase.symm).trans (m.inv_hom_id_assoc p)⟩⟩
  refine ⟨hprojective, Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 2, ?_⟩
  simpa [P] using Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 3) (by decide)

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- A square-one smooth rational prime supplies a degree-one morphism to the
projective plane. On the minimal surface that morphism is an isomorphism. -/
theorem exists_plane_iso_of_square_one (hm : A.IsMinimal) (C : MMP.Mori.PrimeDivisor A.X)
    (hC : MMP.Mori.IsSmoothRationalCurve A.s C.idealSheaf)
    (hsq : A.primeDegree (Finsupp.single C 1) C = 1) :
    ∃ e : A.X ≅ AlgebraicGeometry.Proj (polyGrading k 2), e.hom ≫ projToSpecCoeff k 2 = A.s := by
  let p := projToSpecCoeff k 2
  let H : Divisor A.X := Finsupp.single C 1
  let M := twistingSheaf (polyGrading k 2) (1 : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 2) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2) (1 : ℤ)
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) H).isInvertibleModule_divisorialSheaf
  obtain ⟨q, hq, ⟨e⟩⟩ := A.exists_rational_prime_system C hC 1 hsq
  let T := (Scheme.Modules.pullback q).obj M
  letI : SheafOfModules.IsInvertible A.X.presheaf A.X.ringCatSheaf.2 T :=
    AlgebraicGeometry.isInvertible_pullbackObj q M
  let eH : T ≅ Divisor.divisorialSheaf H := e
  have hnum : surfacePair A.s A.surface.2.2.le T T = 1 :=
    (surfacePair_congr_left A.s _ T eH).trans ((surfacePair_congr_right A.s _ (Divisor.divisorialSheaf H) eH).trans
      ((A.divisorPair_single_eq_primeDegree C H).trans hsq))
  letI : IsIso q := A.isIso_of_surfacePair_pullback_eq_one hm p
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) q hq M M hnum
  exact ⟨asIso q, hq⟩

end CastelnuovoSurface

end DelPezzo
