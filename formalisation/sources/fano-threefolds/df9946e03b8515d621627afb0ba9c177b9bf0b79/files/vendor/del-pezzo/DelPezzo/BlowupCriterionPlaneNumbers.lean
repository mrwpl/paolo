import DelPezzo.BlowupCriterionPlane
import DelPezzo.BlowupCriterionEquations
import DelPezzo.BlowupCriterionPlanePairing
import DelPezzo.BlowupCriterionSquare

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.BlowupCriterion

variable (k : Type u) [Field k]

local notation "P₂" => AlgebraicGeometry.Proj (polyGrading k 2)
local notation "s₂" => projToSpecCoeff k 2

noncomputable def planePrimeDegree (C : MMP.Mori.PrimeDivisor P₂) : ℤ :=
  (Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).symm (planePrimeClass k C)

theorem twist_planePrimeDegree (C : MMP.Mori.PrimeDivisor P₂) :
    Stacks.PicardUFD.twistPicardHom k 2 (planePrimeDegree k C) = planePrimeClass k C :=
  (Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).apply_symm_apply _

theorem planePrimeDegree_eq_of_class (C : MMP.Mori.PrimeDivisor P₂) {d : ℤ}
    (h : planePrimeClass k C = Stacks.PicardUFD.twistPicardHom k 2 d) : planePrimeDegree k C = d :=
  (Stacks.PicardUFD.twistPicardAddEquiv k 2 (by decide)).injective ((twist_planePrimeDegree k C).trans h)

theorem plane_canonicalSquare : CanonicalSquareIs s₂ 9 := by
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : AlgebraicGeometry.IsProjectiveVariety k s₂ := hP.1
  letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 (-3)
  let e := planeCanonicalIsoTwist k
  letI := invertible_of_iso (X := P₂) e.symm
  apply (canonicalSquareIs_iff s₂ hP.2.2.le 9).2
  exact (surfacePair_congr_left s₂ hP.2.2.le (canonicalBundle s₂) e).trans
    ((surfacePair_congr_right s₂ hP.2.2.le (twistingSheaf (polyGrading k 2) (-3)) e).trans
      ((planeTwistPair k hP.2.2.le (-3) (-3)).trans (by norm_num)))

/-- The canonical square of the blowup of the reduced set, without a size restriction. -/
theorem planeBlowup_canonicalSquare [IsAlgClosed k] (S : Finset P₂) (hc : IsClosed (S : Set P₂))
    (hp : ∀ p ∈ S, IsClosed ({p} : Set P₂)) :
    CanonicalSquareIs (blowUpToBase (OrdinaryCentres.finiteIdeal S hc) ≫ s₂) (9 - S.card) :=
  finiteBlowup_canonicalSquare s₂ (polynomialPlane_isSmoothProjectiveIntegralSurface k)
    (plane_canonicalSquare k) S hc hp

/-- The canonical degree and square of each integral plane curve are determined by
the degree of its homogeneous equation. -/
theorem planePrime_intersections [IsAlgClosed k] [CharZero k] (C : MMP.Mori.PrimeDivisor P₂)
    (K : Divisor P₂) (hK : (polynomialPlaneSurface k).IsCanonical K) :
    (polynomialPlaneSurface k).primeDegree K C = -3 * planePrimeDegree k C ∧
      (polynomialPlaneSurface k).primeDegree (Finsupp.single C 1) C = (planePrimeDegree k C)^2 := by
  let A := polynomialPlaneSurface k
  let D : Divisor P₂ := Finsupp.single C 1
  let d := planePrimeDegree k C
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : AlgebraicGeometry.IsProjectiveVariety k s₂ := hP.1
  letI : Smooth s₂ := hP.2.1
  letI : IsLocallyNoetherian P₂ := LocallyOfFiniteType.isLocallyNoetherian s₂
  letI : IsNormal P₂ := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s₂)
  letI : CompactSpace P₂ := QuasiCompact.compactSpace_of_compactSpace s₂
  let sm := (MMP.Mori.isSmoothScheme_iff s₂).2 hP.2.1
  let cart := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  letI := (cart D).isInvertibleModule_divisorialSheaf
  letI := (cart K).isInvertibleModule_divisorialSheaf
  letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 d
  letI := Stacks.PicardUFD.isInvertible_twistingSheaf k 2 (-3)
  obtain ⟨eK⟩ := canonicalDivisor_global_iso s₂ sm (K := K) hK
  let w := eK ≪≫ planeCanonicalIsoTwist k
  obtain ⟨e⟩ : Nonempty (D.divisorialSheaf ≅ twistingSheaf (polyGrading k 2) d) :=
    (Scheme.picardClass_eq_iff P₂ _ _ _ _).1
      ((planePrimeClass_eq_divisorial k C).symm.trans (twist_planePrimeDegree k C).symm)
  constructor
  · rw [← A.divisorPair_single_eq_primeDegree C K]
    change surfacePair s₂ hP.2.2.le D.divisorialSheaf K.divisorialSheaf = -3 * d
    exact (surfacePair_congr_left s₂ hP.2.2.le K.divisorialSheaf e).trans
      ((surfacePair_congr_right s₂ hP.2.2.le (twistingSheaf (polyGrading k 2) d) w).trans
        ((planeTwistPair k hP.2.2.le d (-3)).trans (mul_comm ..)))
  · rw [← A.divisorPair_single_eq_primeDegree C (Finsupp.single C 1)]
    change surfacePair s₂ hP.2.2.le D.divisorialSheaf D.divisorialSheaf = d^2
    exact (surfacePair_congr_left s₂ hP.2.2.le D.divisorialSheaf e).trans
      ((surfacePair_congr_right s₂ hP.2.2.le (twistingSheaf (polyGrading k 2) d) e).trans
        ((planeTwistPair k hP.2.2.le d d).trans (sq d).symm))

end DelPezzo.BlowupCriterion
