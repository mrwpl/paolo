import DelPezzo.GeneralPositionOpenChartData
import DelPezzo.GeneralPositionOpenAffineJets
import DelPezzo.BlowupCriterionEquationTransform

open CategoryTheory AlgebraicGeometry MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.ProjectiveChart (sectionsChartEquiv dehomCoeff)

universe u

namespace DelPezzo.PlaneConfiguration

variable (k : Type u) [Field k] (q : Point k) (i : Fin 3)
    (hp : value k q ∈ pivotOpen k i)
    (hprime : ((pivotAffine k i).primeIdealOf ⟨value k q, hp⟩).asIdeal =
      RingHom.ker ((eval (chartCoords k q i hp)).comp (sectionsChartEquiv k i).symm.toRingHom))

include hprime in
/-- The order test in the plane stalk is the ordinary evaluation-ideal test
on any standard affine chart containing the given rational point. -/
theorem planeEquation_stalk_le_pow_iff_evalKer {d : ℕ} (F : polyGrading k 2 d) (t : ℕ) :
    (planeEquationIdeal k F).stalkIdeal (value k q) ≤
      IsLocalRing.maximalIdeal ((plane k).left.presheaf.stalk (value k q)) ^ t ↔
    dehomCoeff k i F.val ∈ RingHom.ker (eval (chartCoords k q i hp)) ^ t := by
  let Xp := (plane k).left
  let U := pivotOpen k i
  let x := value k q
  let y : U := ⟨x, hp⟩
  let L := Xp.presheaf.stalk x
  let P := ((pivotAffine k i).primeIdealOf y).asIdeal
  let a := chartCoords k q i hp
  let e := sectionsChartEquiv k i
  let f := dehomCoeff k i F.val
  let J := RingHom.ker (eval a)
  have heq : P = RingHom.ker ((eval a).comp e.symm.toRingHom) := hprime
  haveI : P.IsMaximal := by
    rw [heq]
    apply RingHom.ker_isMaximal_of_surjective
    intro c
    exact ⟨e (C c), by simp⟩
  have hmap : P = Ideal.map e.toRingHom J := calc
    P = RingHom.ker ((eval a).comp e.symm.toRingHom) := heq
    _ = J.comap e.symm.toRingHom := rfl
    _ = _ := Ideal.comap_symm e
  letI : Algebra Γ(Xp, U) L := (Xp.presheaf.germ U x hp).hom.toAlgebra
  haveI : IsLocalization.AtPrime L P := (pivotAffine k i).isLocalization_stalk y
  let xi : polyGrading k 2 1 := ⟨MvPolynomial.X i, Stacks.ProjectiveChart.X_mem_degree_one k i⟩
  have hfrac := Stacks.ProjectiveChart.sectionsChartEquiv_dehomCoeff k i d F.val
    (by simpa using F.2)
  refine (BlowupCriterion.planeEquation_stalk_le_pow_iff_chartFraction F xi x hp t).trans ?_
  rw [← hfrac]
  change e f ∈ (IsLocalRing.maximalIdeal L ^ t).under Γ(Xp, U) ↔ f ∈ J ^ t
  rw [IsLocalization.AtPrime.under_maximalIdeal_pow P L t, hmap, ← Ideal.map_pow]
  exact Ideal.apply_mem_of_equiv_iff (f := e) (I := J ^ t) (x := f)

include hprime in
/-- Scheme-theoretic incidence with a homogeneous hypersurface is evaluation
of the dehomogenized polynomial at the chart coordinates. -/
theorem mem_planeEquation_support_iff_eval {d : ℕ} (F : polyGrading k 2 d) :
    value k q ∈ (planeEquationIdeal k F).support ↔
      eval (chartCoords k q i hp) (dehomCoeff k i F.val) = 0 := by
  let I := planeEquationIdeal k F
  let x := value k q
  let L := (plane k).left.presheaf.stalk x
  have horder := planeEquation_stalk_le_pow_iff_evalKer k q i hp hprime F 1
  simp only [pow_one] at horder
  refine Iff.trans (b := I.stalkIdeal x ≤ IsLocalRing.maximalIdeal L) ?_ horder
  constructor
  · exact fun h => I.stalkIdeal_le_maximalIdeal_of_mem_support h
  · intro h
    by_contra hn
    rw [I.stalkIdeal_eq_top_of_notMem_support hn] at h
    exact (IsLocalRing.maximalIdeal.isMaximal L).ne_top (top_unique h)

include hprime in
/-- The double-point test in `PlaneGeneralPosition` uses the value and the
two partial derivatives of the same dehomogenized homogeneous equation. -/
theorem planeEquation_stalk_le_sq_iff_evalJet {d : ℕ} (F : polyGrading k 2 d) :
    (planeEquationIdeal k F).stalkIdeal (value k q) ≤
      IsLocalRing.maximalIdeal ((plane k).left.presheaf.stalk (value k q)) ^ 2 ↔
    eval (chartCoords k q i hp) (dehomCoeff k i F.val) = 0 ∧
      ∀ j : Fin 2, eval (chartCoords k q i hp) (pderiv j (dehomCoeff k i F.val)) = 0 :=
  (planeEquation_stalk_le_pow_iff_evalKer k q i hp hprime F 2).trans
    (mem_evalKer_sq_iff _ _)

end DelPezzo.PlaneConfiguration
