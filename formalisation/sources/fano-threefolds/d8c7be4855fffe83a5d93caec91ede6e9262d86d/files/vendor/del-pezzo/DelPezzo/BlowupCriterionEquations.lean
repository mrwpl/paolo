import DelPezzo.BlowupCriterionProposal
import MMP.AlgebraicGeometry.Resolution.DivisorialPart
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic
import StacksFrontier.AlgebraicGeometry.Divisors.DivisorPicardClass
import StacksFrontier.AlgebraicGeometry.Divisors.RegularSectionIntegral
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor)

universe u

namespace DelPezzo.BlowupCriterion

variable (k : Type u) [Field k]

local notation "P₂" => AlgebraicGeometry.Proj (polyGrading k 2)

local instance planeSmooth : Smooth (projToSpecCoeff k 2) :=
  (polynomialPlane_isSmoothProjectiveIntegralSurface k).2.1

local instance planeIntegral : IsIntegral P₂ :=
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 2

local instance planeNoetherian : IsLocallyNoetherian P₂ :=
  LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 2)

local instance planeNormal : IsNormal P₂ :=
  isNormal_of_isRegular _ (isRegular_of_smooth_over_field (projToSpecCoeff k 2))

local instance planeCompact : CompactSpace P₂ :=
  letI : AlgebraicGeometry.IsProjectiveVariety k (projToSpecCoeff k 2) :=
    (polynomialPlane_isSmoothProjectiveIntegralSurface k).1
  QuasiCompact.compactSpace_of_compactSpace (projToSpecCoeff k 2)

/-- The hypersurface of a nonzero homogeneous form is an effective Cartier divisor,
including when the form has repeated factors. -/
theorem planeEquation_cartier {d : ℕ} (F : polyGrading k 2 d)
    (hF : (F : MvPolynomial (Fin 3) k) ≠ 0) :
    Stacks.Divisors.IsEffectiveCartierDivisor (planeEquationIdeal k F) := by
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 2) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2) (d : ℤ)
  exact isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := P₂)
    (twistingSheaf (polyGrading k 2) (d : ℤ)) (degreeSection (polyGrading k 2) d F)
    (Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 2 d F hF)

/-- The invertible sheaf of the actual zero divisor of a degree-`d` form is
the degree-`d` twist. -/
theorem planeEquation_picardClass {d : ℕ} (F : polyGrading k 2 d)
    (hF : (F : MvPolynomial (Fin 3) k) ≠ 0) :
    letI := planeEquation_cartier k F hF
    Stacks.Divisors.picardClass (planeEquationIdeal k F) =
      Stacks.PicardUFD.twistPicardHom k 2 (d : ℤ) := by
  letI := planeEquation_cartier k F hF
  let L : (P₂).Modules := twistingSheaf (polyGrading k 2) (d : ℤ)
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    (polyGrading k 2) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2) (d : ℤ)
  let s := degreeSection (polyGrading k 2) d F
  let t := Stacks.PresheafOfModules.sectionOfTop L.val s
  have ht : t.eval (Opposite.op ⊤) = s :=
    Stacks.PresheafOfModules.sectionOfTop_val_top _ _
  have hreg := isRegularSection_of_eval_top_ne_zero (X := P₂) L t
    (ht.symm ▸ Stacks.ProjectiveSpace.Cohomology.degreeSection_ne_zero k 2 d F hF)
  have e := invertibleSheafIsoZeroSchemeOfIsRegularSection (X := P₂) L t hreg
  have hI : zeroScheme P₂ L (t.eval (Opposite.op ⊤)) = planeEquationIdeal k F :=
    congrArg (zeroScheme P₂ L) ht
  apply (Scheme.picardClass_eq_iff P₂ _ _ _ _).2
  exact ⟨(e ≪≫ eqToIso (congrArg Stacks.Divisors.modulesInvertibleSheaf hI)).symm⟩

/-- Plane primes are effective Cartier divisors, including singular plane curves. -/
theorem planePrime_cartier (C : MMP.Mori.PrimeDivisor P₂) :
    Stacks.Divisors.IsEffectiveCartierDivisor C.idealSheaf :=
  MMP.Threefold.Resolution.isEffectiveCartierDivisor_idealSheaf_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff (projToSpecCoeff k 2)).2 (planeSmooth k)) C

/-- The class of the actual invertible sheaf of an integral plane curve. -/
noncomputable def planePrimeClass (C : MMP.Mori.PrimeDivisor P₂) : Stacks.Picard.ofScheme P₂ :=
  letI := planePrime_cartier k C
  Stacks.Divisors.picardClass C.idealSheaf

/-- The class used for plane equations agrees with the divisorial sheaf of
the coefficient-one Weil divisor. -/
theorem planePrimeClass_eq_divisorial (C : MMP.Mori.PrimeDivisor P₂) :
    let D : Divisor P₂ := Finsupp.single C 1
    let hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff (projToSpecCoeff k 2)).2 (planeSmooth k)) D
    planePrimeClass k C = Scheme.picardClass P₂ D.divisorialSheaf hD.isInvertibleModule_divisorialSheaf := by
  let D : Divisor P₂ := Finsupp.single C 1
  let hD := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff (projToSpecCoeff k 2)).2 (planeSmooth k)) D
  letI := planePrime_cartier k C
  obtain ⟨e⟩ := MMP.Threefold.Resolution.nonempty_divisorialSheaf_single_iso_invertibleSheaf' C
    (planePrime_cartier k C) hD
  exact (Scheme.picardClass_eq_iff P₂ _ _ _ _).2 ⟨e.symm⟩

/-- Every integral plane prime has an actual homogeneous equation of positive degree.
The equality is of scheme ideals; the same degree gives its class in the Picard group. -/
theorem exists_planePrime_equation (C : MMP.Mori.PrimeDivisor P₂) :
    ∃ d : ℕ, 0 < d ∧ ∃ F : polyGrading k 2 d, (F : MvPolynomial (Fin 3) k) ≠ 0 ∧
      C.idealSheaf = planeEquationIdeal k F ∧
      planePrimeClass k C = Stacks.PicardUFD.twistPicardHom k 2 (d : ℤ) := by
  let Z := C.idealSheaf.subscheme
  let j := C.idealSheaf.subschemeι
  letI : IsIntegral Z := C.integral
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian j
  have hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  have hZ := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two hP.1.toIsVariety hP.2.2 C
  have hequi : ∀ W ∈ irreducibleComponents Z, topologicalKrullDim W = 1 := by
    intro W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph).trans hZ.2
  let D := ProjectiveSpectrum.Proj.planeCurveData k j (PlaneConic.hasNoEmbeddedPoints_of_isIntegral Z) hequi
  let F : polyGrading k 2 D.deg := ⟨D.F, D.isHomogeneous⟩
  have he : C.idealSheaf = planeEquationIdeal k F :=
    (Scheme.IdealSheafData.ker_subschemeι _).symm.trans
      (ProjectiveSpectrum.Proj.projectiveSpace_ker_eq_zeroScheme_of_idealOfClosedSubscheme_eq_span
        k 3 j F D.span_eq)
  letI := planePrime_cartier k C
  letI := planeEquation_cartier k F D.F_ne_zero
  exact ⟨D.deg, D.deg_pos, F, D.F_ne_zero, he,
    (Stacks.Divisors.picardClass_congr he).trans (planeEquation_picardClass k F D.F_ne_zero)⟩

/-- The finite point multiplicity of a plane prime is its maximal-ideal order. -/
theorem prime_stalk_le_pow_iff (C : MMP.Mori.PrimeDivisor P₂) (p : P₂) (t : ℕ) :
    C.idealSheaf.stalkIdeal p ≤ IsLocalRing.maximalIdeal ((P₂).presheaf.stalk p) ^ t ↔
      t ≤ (C.multiplicityAt p).toNat := by
  have hf := MMP.Threefold.Resolution.multiplicityAt_ne_top C (planePrime_cartier k C) p
  rw [← ENat.natCast_le_natCast, ENat.coe_toNat hf]
  exact (MMP.Resolution.natCast_le_idealOrder_iff' (C.idealSheaf.stalkIdeal p) t).symm

/-- A positive multiplicity puts the point on the actual support of the prime. -/
theorem mem_support_of_prime_multiplicity_pos (C : MMP.Mori.PrimeDivisor P₂) (p : P₂)
    (h : 0 < (C.multiplicityAt p).toNat) : p ∈ C.support := by
  by_contra hn
  rw [C.multiplicityAt_eq_zero_of_notMem hn, ENat.toNat_zero] at h
  exact (Nat.lt_irrefl 0) h

end DelPezzo.BlowupCriterion
