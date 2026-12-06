import DelPezzo.CastelnuovoCoefficientSpecialization
import DelPezzo.CastelnuovoMarkedEuler
import DelPezzo.CastelnuovoMarkedHypersurface
import DelPezzo.CastelnuovoSurfaceRefinement
import DelPezzo.CastelnuovoWeightedFamily
import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenus
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open Stacks.ProjectiveCohomology
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic (eulerSum)

universe u

namespace DelPezzo.LowDegreeIncidence.Quartic

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

private def factors : Fin 15 → Fin 3 × Fin 3 × Fin 3 × Fin 3 :=
  ![(0,0,0,2), (0,0,1,2), (0,1,1,2), (1,1,1,2), (0,0,2,2), (0,1,2,2),
    (1,1,2,2), (0,2,2,2), (1,2,2,2), (2,2,2,2), (0,0,0,0), (0,0,0,1),
    (0,0,1,1), (0,1,1,1), (1,1,1,1)]

private def quarticIndex (i : Fin 15) : {m : Fin 3 →₀ ℕ | m.degree = 4} :=
  ⟨Finsupp.single (factors i).1 1 + Finsupp.single (factors i).2.1 1 +
    Finsupp.single (factors i).2.2.1 1 + Finsupp.single (factors i).2.2.2 1, by simp⟩

private def quarticIndexEquiv : Fin 15 ≃ {m : Fin 3 →₀ ℕ | m.degree = 4} := by
  let c (i : Fin 15) := 5 ^ (factors i).1.val + 5 ^ (factors i).2.1.val +
    5 ^ (factors i).2.2.1.val + 5 ^ (factors i).2.2.2.val
  let v (m : Fin 3 →₀ ℕ) := m 0 + 5 * m 1 + 25 * m 2
  have he (i : Fin 15) : v (quarticIndex i).1 = c i := by
    fin_cases i <;> norm_num [c, v, quarticIndex, factors, Finsupp.single_apply]
  have hu : ∀ i j : Fin 15, c i = c j → i = j := by decide
  have inj : Function.Injective quarticIndex :=
    fun i j h => hu i j ((he i).symm.trans ((congrArg (fun m => v m.1) h).trans (he j)))
  have h : Nat.card {m : Fin 3 →₀ ℕ | m.degree = 4} = 15 := by
    rw [MvPolynomial.nat_card_degree_eq]
    decide
  letI := Nat.finite_of_card_ne_zero (by rw [h]; decide)
  exact Equiv.ofBijective quarticIndex ((Nat.bijective_iff_injective_and_card _).2
    ⟨inj, by rw [Nat.card_fin, h]⟩)

private def quarticBasis (R : Type u) [CommRing R] :
    Module.Basis (Fin 15) R (homogeneousSubmodule (Fin 3) R 4) :=
  (basisHomogeneousSubmodule (Fin 3) R 4).reindex quarticIndexEquiv.symm

private theorem quarticBasis_apply (R : Type u) [CommRing R] (i : Fin 15) :
    (quarticBasis R i : MvPolynomial (Fin 3) R) =
      X (factors i).1 * X (factors i).2.1 * X (factors i).2.2.1 * X (factors i).2.2.2 := by
  rw [show quarticBasis R i = basisHomogeneousSubmodule (Fin 3) R 4 (quarticIndex i)
    from Module.Basis.reindex_apply _ _ _, MvPolynomial.coe_basisHomogeneousSubmodule_apply]
  change monomial (_ + _ + _ + _) 1 = _
  rw [monomial_add_single, monomial_add_single, monomial_add_single, pow_one, pow_one, pow_one]
  rfl

/-- The actual ternary quartic with the translated coordinates used by the marking. -/
def homogeneousForm {R : Type u} [CommRing R] (a : Fin 15 → R) :
    homogeneousSubmodule (Fin 3) R 4 :=
  ∑ i : Fin 15, (if i = 0 ∨ i = 14 then a i + 1 else a i) • quarticBasis R i

theorem homogeneousForm_polynomial {R : Type u} [CommRing R] (a : Fin 15 → R) :
    (homogeneousForm a : MvPolynomial (Fin 3) R) = form (fun i => C (a i)) (X 0) (X 1) (X 2) := by
  simp [homogeneousForm, Fin.sum_univ_succ, quarticBasis_apply, form, normalTerms,
    MvPolynomial.smul_eq_C_mul, factors]
  <;> ring

theorem homogeneousForm_surjective {R : Type u} [CommRing R] :
    Function.Surjective (homogeneousForm (R := R)) := by
  intro F
  let c := (quarticBasis R).repr F
  let a (i : Fin 15) := if i = 0 ∨ i = 14 then c i - 1 else c i
  refine ⟨a, Eq.trans ?_ ((quarticBasis R).sum_repr F)⟩
  unfold homogeneousForm
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i = 0 ∨ i = 14 <;> simp [a, c, h]

/-- The weighted double plane of a specified homogeneous quartic F. Its coordinate
ring is the quotient by w²−F and its structure morphism is taken over R. -/
def doubleCover {R : Type u} [CommRing R] (F : homogeneousSubmodule (Fin 3) R 4) :
    WeightedHypersurface.Equation R ![1, 1, 1, 2] 4 where
  polynomial := X 3 ^ 2 - MvPolynomial.rename Fin.castSucc (F : MvPolynomial (Fin 3) R)
  homogeneous := by
    have hy : IsWeightedHomogeneous ![1, 1, 1, 2] (X 3 : MvPolynomial (Fin 4) R) 2 :=
      isWeightedHomogeneous_X (R := R) _ 3
    apply (hy.pow 2).sub
    rw [MvPolynomial.rename_eq_aeval]
    refine GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous
      (weightedHomogeneousSubmodule R ![1, 1, 1, 2]) (d := (1 : Fin 3 → ℕ)) ?_ F.2
    intro j
    fin_cases j <;> exact isWeightedHomogeneous_X (R := R) _ _

private theorem weightedEquation_ext {R : Type u} [CommRing R]
    {V W : WeightedHypersurface.Equation R ![1, 1, 1, 2] 4}
    (h : V.polynomial = W.polynomial) : V = W := by
  cases V; cases W; cases h; rfl

private theorem doubleCover_polynomial {R : Type u} [CommRing R] (a : Fin 15 → R) :
    (doubleCover (homogeneousForm a)).polynomial = X 3 ^ 2 -
      form (fun i => C (a i)) (X 0) (X 1) (X 2) := by
  simp [doubleCover, homogeneousForm_polynomial, form, normalTerms]

private theorem map_doubleCover {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (a : Fin 15 → R) : (doubleCover (homogeneousForm a)).map φ = doubleCover (homogeneousForm (φ ∘ a)) := by
  apply weightedEquation_ext
  simp [WeightedHypersurface.Equation.map, doubleCover_polynomial, form, normalTerms]

theorem exists_isPullback_doubleCover {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (a : Fin 15 → R) :
    ∃ j : (doubleCover (homogeneousForm (φ ∘ a))).model ⟶ (doubleCover (homogeneousForm a)).model,
      IsPullback j (doubleCover (homogeneousForm (φ ∘ a))).toSpec (doubleCover (homogeneousForm a)).toSpec
        (Spec.map (CommRingCat.ofHom φ)) := by
  let W := doubleCover (homogeneousForm a)
  let P (Q : WeightedHypersurface.Equation S ![1, 1, 1, 2] 4) :=
    ∃ j : Q.model ⟶ W.model, IsPullback j Q.toSpec W.toSpec (Spec.map (CommRingCat.ofHom φ))
  exact (congrArg P (map_doubleCover φ a)).mp (W.exists_isPullback_map φ)

theorem flat_doubleCover {R : Type u} [CommRing R] (F : homogeneousSubmodule (Fin 3) R 4) :
    Flat (doubleCover F).toSpec := by
  let G := MvPolynomial.rename Fin.castSucc (F : MvPolynomial (Fin 3) R)
  have hg : (3 : Fin 4) ∉ G.vars := by
    intro h
    obtain ⟨j, _, hj⟩ := MvPolynomial.mem_vars_rename (Fin.castSucc : Fin 3 → Fin 4) _ h
    exact (Fin.ne_of_lt (Fin.castSucc_lt_last j)) hj
  exact (doubleCover F).flat_toSpec_of_variable_power_sub 3 2 (by decide) G hg rfl

private def fieldEquation {k : Type u} [Field k] (a : Fin 15 → k) :
    WeightedHypersurface.Equation k ![1, 1, 1, 2] 4 :=
  ⟨(equation a).polynomial, (equation a).homogeneous⟩

private theorem markedLine {k : Type u} [Field k] (x : Fin 15 → k) :
    let W := doubleCover (homogeneousForm (coefficients x))
    ∃ j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ W.model,
      IsClosedImmersion j ∧ j ≫ W.toSpec = projModelToSpec k 1 := by
  dsimp only
  rw [show doubleCover (homogeneousForm (coefficients x)) = fieldEquation (coefficients x) from
    weightedEquation_ext (doubleCover_polynomial (coefficients x))]
  exact exists_embedded_line x

private theorem eval_marking {k K : Type u} [Field k] [Field K] [Algebra k K] (x : Fin 15 → K) :
    (fun j => aeval x (coordinateMap k (X j))) = coefficients x := by
  funext j
  fin_cases j <;> simp [coordinateMap, coefficients, map_ofNat]

/-- Every smooth integral double-plane surface cut out by a ternary quartic has
an invertible sheaf with Euler characteristic strictly smaller than χ(O). -/
theorem hasEulerLineBundle_of_smooth_doubleCover {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (F : homogeneousSubmodule (Fin 3) k 4) [Smooth (doubleCover F).toSpec] [IsIntegral (doubleCover F).model]
    (hd : topologicalKrullDim (doubleCover F).model = 2) : HasEulerLineBundle (· < ·) (doubleCover F).toSpec := by
  obtain ⟨a, rfl⟩ := homogeneousForm_surjective F
  let R := MvPolynomial (Fin 15) k
  let v := (X : Fin 15 → R)
  let W := doubleCover (homogeneousForm v)
  let f := W.toSpec
  let b := Spec.map (CommRingCat.ofHom (MvPolynomial.eval a))
  let V := doubleCover (homogeneousForm a)
  have hspecial := exists_isPullback_doubleCover (MvPolynomial.eval a) v
  have heval : (MvPolynomial.eval a) ∘ v = a := funext fun j => MvPolynomial.eval_X j
  rw [heval] at hspecial
  obtain ⟨i, hi⟩ := hspecial
  letI : IsProper f := W.isProper_toSpec (by intro j; fin_cases j <;> decide)
  letI : Flat f := flat_doubleCover _
  letI : LocallyOfFinitePresentation f := W.finitePresentation_toSpec.locallyOfFinitePresentation
  obtain ⟨V₀, hbV, hsV⟩ := exists_mem_open_smooth_of_cartesian_member f b i V.toSpec hi (IsLocalRing.closedPoint k)
  letI : Smooth (f ∣_ V₀) := hsV
  letI : IsProper (f ∣_ V₀) := IsZariskiLocalAtTarget.restrict (P := @IsProper) (inferInstance : IsProper f) V₀
  obtain ⟨U, hbU, hsU, hpU, hgeom⟩ :=
    exists_open_surface_fibres_on_smooth_proper_locus f b i V.toSpec hi hd V₀ hbV
  letI : Smooth (f ∣_ U) := hsU
  letI : IsProper (f ∣_ U) := hpU
  apply hasEulerLineBundle_of_dominant_polynomialMarking (P := (· < ·)) (coordinateMap k)
    (isDominant_coefficientMorphism k) f a U hbU i V.toSpec hi
  intro K _ _ x
  dsimp only
  rw [eval_marking]
  intro hmem
  let c := coefficients x
  let φ := (MvPolynomial.aeval (R := k) c).toRingHom
  let T := doubleCover (homogeneousForm c)
  have hm := exists_isPullback_doubleCover φ v
  have hc : φ ∘ v = c := funext fun j => MvPolynomial.aeval_X c j
  rw [hc] at hm
  obtain ⟨j, hj⟩ := hm
  obtain ⟨hp, hs, _, hInt, hdim⟩ := hgeom K (polynomialCoefficientPoint (k := k) c) T.model j T.toSpec hj hmem
  letI : IsProper T.toSpec := hp
  letI : Smooth T.toSpec := hs
  letI : IsIntegral T.model := hInt
  obtain ⟨l, hl, hlk⟩ := markedLine x
  letI := hl
  obtain ⟨L, hL, he⟩ := exists_lineBundle_euler_add_one_of_closed_projectiveLine T.toSpec hdim l
    (hlk.trans (projToSpecCoeff_eq_projModelToSpec K 1).symm)
  exact ⟨_, j, T.toSpec, hj, L, hL,
    (show eulerSum K T.toSpec L < eulerSum K T.toSpec L + 1 by omega).trans_eq he.symm⟩

end

end DelPezzo.LowDegreeIncidence.Quartic
