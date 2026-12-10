import DelPezzo.BlowupCriterionEquations
import DelPezzo.BlowupCriterionEquationOrder
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Decomposition
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierPrimeDivisor

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.Divisors (picardClass picardClass_congr)

universe u

namespace DelPezzo.BlowupCriterion

variable (k : Type u) [Field k]

local notation "P₂" => AlgebraicGeometry.Proj (polyGrading k 2)

set_option maxHeartbeats 600000 in
private theorem picardClass_primeProduct (T : Finset (MMP.Mori.PrimeDivisor P₂))
    (n : MMP.Mori.PrimeDivisor P₂ → ℕ) :
    letI := Stacks.Divisors.isEffectiveCartierDivisor_prod T (fun C => C.idealSheaf) n
      (fun C _ => planePrime_cartier k C)
    picardClass (∏ C ∈ T, C.idealSheaf ^ n C) =
      ∑ C ∈ T, n C • planePrimeClass k C := by
  classical
  have eff (U : Finset (MMP.Mori.PrimeDivisor P₂)) :=
    Stacks.Divisors.isEffectiveCartierDivisor_prod U (fun C => C.idealSheaf) n
      (fun C _ => planePrime_cartier k C)
  induction T using Finset.induction_on with
  | empty =>
    letI := eff ∅
    have he : (∏ C ∈ (∅ : Finset (MMP.Mori.PrimeDivisor P₂)), C.idealSheaf ^ n C) = ⊤ := by
      rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
    simpa only [Finset.sum_empty] using
      (picardClass_congr he).trans (Stacks.Divisors.picardClass_top (X := P₂))
  | insert C T hn ih =>
    letI := planePrime_cartier k C
    letI := eff T
    letI := eff (insert C T)
    have he : (∏ Q ∈ insert C T, Q.idealSheaf ^ n Q) =
        C.idealSheaf ^ n C * ∏ Q ∈ T, Q.idealSheaf ^ n Q :=
      Finset.prod_insert (f := fun Q => Q.idealSheaf ^ n Q) hn
    rw [Finset.sum_insert (f := fun Q => n Q • planePrimeClass k Q) hn]
    calc
      picardClass (∏ Q ∈ insert C T, Q.idealSheaf ^ n Q) =
          picardClass (C.idealSheaf ^ n C * ∏ Q ∈ T, Q.idealSheaf ^ n Q) := picardClass_congr he
      _ = picardClass (C.idealSheaf ^ n C) + picardClass (∏ Q ∈ T, Q.idealSheaf ^ n Q) :=
        Stacks.Divisors.picardClass_mul _ _
      _ = n C • planePrimeClass k C + ∑ Q ∈ T, n Q • planePrimeClass k Q :=
        congrArg₂ (· + ·) ((Stacks.Divisors.picardClass_pow C.idealSheaf (n C)).trans
          (natCast_zsmul _ _)) ih

/-- A positive-degree nonzero plane equation decomposes, scheme-theoretically,
as a finite product of powers of integral plane-curve ideals. The same
coefficients give its degree-`d` Picard class and its exact order at each point. -/
theorem exists_planeEquation_components {d : ℕ} (F : polyGrading k 2 d) (hd : 0 < d)
    (hF : (F : MvPolynomial (Fin 3) k) ≠ 0) :
    ∃ a : MMP.Mori.PrimeDivisor P₂ →₀ ℕ, a ≠ 0 ∧
      planeEquationIdeal k F = a.prod (fun C n => C.idealSheaf ^ n) ∧
      Stacks.PicardUFD.twistPicardHom k 2 (d : ℤ) = a.sum (fun C n => n • planePrimeClass k C) ∧
      ∀ (p : P₂) (t : ℕ), (planeEquationIdeal k F).stalkIdeal p ≤
        IsLocalRing.maximalIdeal ((P₂).presheaf.stalk p) ^ t ↔
        t ≤ a.sum (fun C n => n * (C.multiplicityAt p).toNat) := by
  classical
  let hP := polynomialPlane_isSmoothProjectiveIntegralSurface k
  letI : AlgebraicGeometry.IsProjectiveVariety k (projToSpecCoeff k 2) := hP.1
  letI : Smooth (projToSpecCoeff k 2) := hP.2.1
  letI : IsNoetherian P₂ := isNoetherian_of_locallyOfFiniteType (projToSpecCoeff k 2)
  letI : IsIntegral P₂ := hP.1.toIsVariety.toIsIntegral
  let I := planeEquationIdeal k F
  letI : Stacks.Divisors.IsEffectiveCartierDivisor I := planeEquation_cartier k F hF
  have hreg := isRegular_of_smooth_over_field (projToSpecCoeff k 2)
  obtain ⟨S, hS, hcov⟩ := exists_integral_effectiveCartierDivisors_cover_supportSet I
    (planeEquation_cartier k F hF) (Or.inr hreg)
  have cover (x : P₂) (hx : x ∈ I.supportSet) :
      ∃ C : MMP.Mori.PrimeDivisor P₂, x ∈ C.idealSheaf.supportSet := by
    obtain ⟨J, hJ, hxJ⟩ := hcov x hx
    letI : IsIntegral J.subscheme := (hS J hJ).1
    exact ⟨PrimeDivisor.ofEffectiveCartier J (hS J hJ).2, hxJ⟩
  obtain ⟨a, hfact⟩ := exists_finsupp_eq_prod_of_support_cover I (planeEquation_cartier k F hF)
    (fun C : MMP.Mori.PrimeDivisor P₂ => C.idealSheaf)
    (fun C => ⟨C.integral, planePrime_cartier k C⟩) cover
  letI : Stacks.Divisors.IsEffectiveCartierDivisor (a.prod (fun C n => C.idealSheaf ^ n)) :=
    Stacks.Divisors.isEffectiveCartierDivisor_prod a.support _ a (fun C _ => planePrime_cartier k C)
  have hclass : Stacks.PicardUFD.twistPicardHom k 2 (d : ℤ) =
      a.sum (fun C n => n • planePrimeClass k C) :=
    (planeEquation_picardClass k F hF).symm.trans
      ((picardClass_congr hfact).trans (picardClass_primeProduct k a.support a))
  have ha : a ≠ 0 := by
    intro h
    have he : Stacks.PicardUFD.twistPicardHom k 2 (d : ℤ) = Stacks.PicardUFD.twistPicardHom k 2 0 := by
      simpa only [h, Finsupp.sum_zero_index, map_zero] using hclass
    have hz := Stacks.PicardUFD.twistPicardHom_injective k 2 (by decide) he
    omega
  refine ⟨a, ha, hfact, hclass, fun p t => ?_⟩
  change I.stalkIdeal p ≤ _ ↔ _
  rw [hfact]
  exact stalk_primeProduct_le_pow_iff a (planePrime_cartier k) p
    (isRegularLocalRing_stalk_of_smooth_over_field (projToSpecCoeff k 2) p) t

end DelPezzo.BlowupCriterion
