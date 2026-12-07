import DelPezzo.CastelnuovoCoefficientSpecialization
import DelPezzo.CastelnuovoMarkedEuler
import DelPezzo.CastelnuovoSurfaceRefinement
import DelPezzo.CastelnuovoWeightedFamily
import DelPezzo.CastelnuovoWeightedSection
import Mathlib.Algebra.Polynomial.Homogenize
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TopologicalSpace
open Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open DelPezzo.WeierstrassIncidence

universe u

namespace DelPezzo.WeightedSextic

noncomputable section

private def rhs {R : Type u} [CommRing R] (a : Fin 12 → R) (s t z : R) : R :=
  z ^ 3 + quartic a s t * z + sextic a s t

private theorem weighted_term {R : Type u} [CommRing R] (a : R) (i j : ℕ) :
    IsWeightedHomogeneous weights
      (C a * X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 4) R) (i + j) := by
  have hs : IsWeightedHomogeneous weights (X 0 : MvPolynomial (Fin 4) R) 1 :=
    isWeightedHomogeneous_X (R := R) weights 0
  have ht : IsWeightedHomogeneous weights (X 1 : MvPolynomial (Fin 4) R) 1 :=
    isWeightedHomogeneous_X (R := R) weights 1
  simpa [nsmul_eq_mul] using (((hs.pow i).C_mul a).mul (ht.pow j))

/-- The same equation over every coefficient ring, including the polynomial
ring in the twelve parameters of the family. -/
def familyEquation {R : Type u} [CommRing R] (a : Fin 12 → R) :
    WeightedHypersurface.Equation R weights 6 where
  polynomial := X 3 ^ 2 - rhs (fun i => C (a i)) (X 0) (X 1) (X 2)
  homogeneous := by
    have hf : IsWeightedHomogeneous weights
        (quartic (fun i => C (a i)) (X 0) (X 1) : MvPolynomial (Fin 4) R) 4 := by
      simpa only [quartic, pow_zero, pow_one, mul_one] using
        (((((weighted_term (a 0) 4 0).add (weighted_term (a 1) 3 1)).add
          (weighted_term (a 2) 2 2)).add (weighted_term (a 3) 1 3)).add
          (weighted_term (a 4) 0 4))
    have hg : IsWeightedHomogeneous weights
        (sextic (fun i => C (a i)) (X 0) (X 1) : MvPolynomial (Fin 4) R) 6 := by
      simpa only [sextic, pow_zero, pow_one, mul_one] using
        (((((((weighted_term (a 5) 6 0).add (weighted_term (a 6) 5 1)).add
          (weighted_term (a 7) 4 2)).add (weighted_term (a 8) 3 3)).add
          (weighted_term (a 9) 2 4)).add (weighted_term (a 10) 1 5)).add
          (weighted_term (a 11) 0 6))
    have hz : IsWeightedHomogeneous weights (X 2 : MvPolynomial (Fin 4) R) 2 :=
      isWeightedHomogeneous_X (R := R) weights 2
    have hy : IsWeightedHomogeneous weights (X 3 : MvPolynomial (Fin 4) R) 3 :=
      isWeightedHomogeneous_X (R := R) weights 3
    exact (hy.pow 2).sub (((hz.pow 3).add (hf.mul hz)).add hg)

private theorem weightedEquation_ext {R : Type u} [CommRing R]
    {V W : WeightedHypersurface.Equation R weights 6} (h : V.polynomial = W.polynomial) : V = W := by
  cases V; cases W; cases h
  rfl

/-- The sextic over the new coefficients is obtained by scalar extension. -/
theorem map_familyEquation {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (a : Fin 12 → R) :
    (familyEquation a).map φ = familyEquation (φ ∘ a) := by
  apply weightedEquation_ext
  simp [familyEquation, WeightedHypersurface.Equation.map, rhs, quartic, sextic]

theorem flat_familyEquation {R : Type u} [CommRing R] (a : Fin 12 → R) :
    Flat (familyEquation a).toSpec := by
  let G : MvPolynomial (Fin 3) R := rhs (fun i => C (a i)) (X 0) (X 1) (X 2)
  let G' := MvPolynomial.rename (Fin.castSucc : Fin 3 → Fin 4) G
  have hg : (3 : Fin 4) ∉ G'.vars := by
    intro h
    obtain ⟨j, _, hj⟩ := MvPolynomial.mem_vars_rename (Fin.castSucc : Fin 3 → Fin 4) G h
    exact (Fin.ne_of_lt (Fin.castSucc_lt_last j)) hj
  apply (familyEquation a).flat_toSpec_of_variable_power_sub 3 2 (by decide) G' hg
  simp [familyEquation, G', G, rhs, quartic, sextic]

private def asWeightedEquation {k : Type u} [Field k] (W : Equation k) :
    WeightedHypersurface.Equation k weights 6 :=
  ⟨W.relation, W.relation_homogeneous⟩

private theorem familyEquation_eq_equationAt {k : Type u} [Field k] (a : Fin 12 → k) :
    familyEquation a = asWeightedEquation (equationAt a) := by
  have hs : binaryInclusion k (X 0) = X 0 := by
    change aeval ![X (0 : Fin 4), X 1] (X (0 : Fin 2) : Binary k) = _
    exact aeval_X _ _
  have ht : binaryInclusion k (X 1) = X 1 := by
    change aeval ![X (0 : Fin 4), X 1] (X (1 : Fin 2) : Binary k) = _
    exact aeval_X _ _
  have hc (b : k) : binaryInclusion k (C b) = C b := (binaryInclusion k).commutes b
  apply weightedEquation_ext
  simp only [familyEquation, asWeightedEquation, Equation.relation, rhs, equationAt, quartic, sextic,
    map_add, map_mul, map_pow, hs, ht, hc]

/-- The literal field model used by the line graph is a cartesian fibre of the
universal weighted-sextic family. -/
theorem exists_isPullback_familyEquation {R K : Type u} [CommRing R] [Field K]
    (φ : R →+* K) (a : Fin 12 → R) :
    ∃ j : (equationAt (φ ∘ a)).model ⟶ (familyEquation a).model,
      IsPullback j (equationAt (φ ∘ a)).structureMap (familyEquation a).toSpec
        (Spec.map (CommRingCat.ofHom φ)) := by
  have h := (familyEquation a).exists_isPullback_map φ
  rw [map_familyEquation, familyEquation_eq_equationAt] at h
  exact h

private theorem binary_expansion {k : Type u} [Field k] {n : ℕ} (F : Binary k)
    (hF : F.IsHomogeneous n) :
    F = ∑ i ∈ Finset.range (n+1), C ((aeval ![Polynomial.X, 1] F : Polynomial k).coeff i) *
      X 0 ^ i * X 1 ^ (n - i) := by
  let f : Polynomial k := MvPolynomial.aeval ![Polynomial.X, 1] F
  calc
    F = f.homogenize n := (Polynomial.homogenize_eq_of_isHomogeneous hF rfl).symm
    _ = _ := by
      rw [Polynomial.homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finsupp.update_eq_add_single (by simp), MvPolynomial.monomial_single_add,
        ← MvPolynomial.C_mul_X_pow_eq_monomial]
      change (X 0 : Binary k) ^ i * (C (f.coeff i) * X 1 ^ (n-i)) = C (f.coeff i) * X 0 ^ i * X 1 ^ (n-i)
      ring

set_option maxHeartbeats 800000 in
/-- Every binary quartic and sextic, including a zero coefficient form, occur
together in the twelve-coordinate family. -/
theorem equationAt_surjective {k : Type u} [Field k] : Function.Surjective (equationAt (k := k)) := by
  intro W
  let f : Polynomial k := aeval ![Polynomial.X, 1] W.f
  let g : Polynomial k := aeval ![Polynomial.X, 1] W.g
  let a : Fin 12 → k := ![f.coeff 4, f.coeff 3, f.coeff 2, f.coeff 1, f.coeff 0,
    g.coeff 6, g.coeff 5, g.coeff 4, g.coeff 3, g.coeff 2, g.coeff 1, g.coeff 0]
  have hf : (equationAt a).f = W.f := by
    refine Eq.trans ?_ (binary_expansion W.f W.hf).symm
    change quartic (fun j => (C (a j) : Binary k)) (X 0) (X 1) =
      ∑ i ∈ Finset.range (4+1), C (f.coeff i) * X 0 ^ i * X 1 ^ (4-i)
    simp [quartic, a, Finset.sum_range_succ]
    <;> ring
  have hg : (equationAt a).g = W.g := by
    refine Eq.trans ?_ (binary_expansion W.g W.hg).symm
    change sextic (fun j => (C (a j) : Binary k)) (X 0) (X 1) =
      ∑ i ∈ Finset.range (6+1), C (g.coeff i) * X 0 ^ i * X 1 ^ (6-i)
    simp [sextic, a, Finset.sum_range_succ]
    <;> ring
  have heq {U V : Equation k} (h₁ : U.f = V.f) (h₂ : U.g = V.g) : U = V := by
    cases U; cases V; cases h₁; cases h₂
    rfl
  exact ⟨a, heq hf hg⟩

private theorem eval_marking {k K : Type u} [Field k] [Field K] [Algebra k K] (x : Fin 12 → K) :
    (fun j => aeval x (coordinateMap k (X j))) = coefficients x := by
  funext j
  fin_cases j <;> simp [coordinateMap, coefficients, map_ofNat]

/-- Every smooth integral surface in the full weighted-sextic family has an
actual invertible sheaf with Euler characteristic strictly smaller than χ(O). -/
theorem hasEulerLineBundle_of_smooth_model {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (W : Equation k) [Smooth W.structureMap] [IsIntegral W.model]
    (hd : topologicalKrullDim W.model = 2) : HasEulerLineBundle (· < ·) W.structureMap := by
  obtain ⟨a, rfl⟩ := equationAt_surjective W
  let R := MvPolynomial (Fin 12) k
  let x₀ := (X : Fin 12 → R)
  let f := (familyEquation x₀).toSpec
  let b := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
  have hspecial := exists_isPullback_familyEquation (MvPolynomial.eval a) x₀
  have heval : (MvPolynomial.eval a) ∘ x₀ = a := funext fun j => MvPolynomial.eval_X j
  rw [heval] at hspecial
  obtain ⟨i, hi⟩ := hspecial
  letI : IsProper f := (familyEquation x₀).isProper_toSpec (by intro j; fin_cases j <;> decide)
  letI : Flat f := flat_familyEquation x₀
  letI : LocallyOfFinitePresentation f := ((familyEquation x₀).finitePresentation_toSpec).locallyOfFinitePresentation
  obtain ⟨V, hbV, hsV⟩ := exists_mem_open_smooth_of_cartesian_member f b i
    (equationAt a).structureMap hi (IsLocalRing.closedPoint k)
  letI : Smooth (f ∣_ V) := hsV
  letI : IsProper (f ∣_ V) := IsZariskiLocalAtTarget.restrict (P := @IsProper) (inferInstance : IsProper f) V
  obtain ⟨U, hbU, hsU, hpU, hgeom⟩ :=
    exists_open_surface_fibres_on_smooth_proper_locus f b i (equationAt a).structureMap hi hd V hbV
  letI : Smooth (f ∣_ U) := hsU
  letI : IsProper (f ∣_ U) := hpU
  apply hasEulerLineBundle_of_dominant_polynomialMarking (P := (· < ·)) (coordinateMap k)
    (isDominant_coefficientMorphism k) f a U hbU i (equationAt a).structureMap hi
  intro K _ _ x
  dsimp only
  rw [eval_marking]
  intro hmem
  let c := coefficients x
  let φ := (MvPolynomial.aeval (R := k) c).toRingHom
  have hm := exists_isPullback_familyEquation φ x₀
  have hc : φ ∘ x₀ = c := funext fun j => MvPolynomial.aeval_X c j
  rw [hc] at hm
  obtain ⟨j, hj⟩ := hm
  let t := (equationAt c).structureMap
  obtain ⟨hp, hs, _, hInt, hdim⟩ := hgeom K (polynomialCoefficientPoint (k := k) c)
    (equationAt c).model j t hj hmem
  letI : IsProper t := hp
  letI : Smooth t := hs
  letI : IsIntegral (equationAt c).model := hInt
  let l := (solutionAt x).projGraph
  have hline : l ≫ t = projToSpecCoeff K 1 :=
    (solutionAt x).projGraph_over.trans (projToSpecCoeff_eq_projModelToSpec K 1).symm
  obtain ⟨L, hL, he⟩ := exists_lineBundle_euler_add_one_of_closed_projectiveLine t hdim l hline
  exact ⟨_, j, t, hj, L, hL, by omega⟩

end

end DelPezzo.WeightedSextic
