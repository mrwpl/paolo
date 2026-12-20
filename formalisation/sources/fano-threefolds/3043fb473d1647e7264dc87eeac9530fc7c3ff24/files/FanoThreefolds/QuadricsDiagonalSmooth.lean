import FanoThreefolds.QuadricsRelations
import Mathlib.Algebra.Polynomial.Roots
import FanoThreefolds.QuadricsConstructionCharts
import FanoThreefolds.QuadricsJacobian
import FanoThreefolds.QuadricsSuppliedGeometry

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The homogeneous equation of a diagonal quadric in the original six coordinates. -/
noncomputable def diagonalQuadric {k : Type u} [Field k] (a : Fin 6 → k) : polyGrading k 5 2 :=
  ⟨∑ i, C (a i) * X i ^ 2,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _⟩

private theorem monic_relPrime_constant {A : Type*} [CommRing A] [IsDomain A]
    {p : Polynomial A} (hp : p.Monic) {a : A} (ha : a ≠ 0) :
    IsRelPrime p (Polynomial.C a) := by
  intro q hqp hqa
  have hdeg : q.natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hqa (Polynomial.C_ne_zero.mpr ha)
  have hq := Polynomial.eq_C_of_natDegree_le_zero hdeg
  have hunit := hp.isUnit_leadingCoeff_of_dvd hqp
  rw [hq, Polynomial.leadingCoeff_C] at hunit
  rw [hq]
  exact hunit.map Polynomial.C

/-- Setting the coefficient of the first square to zero makes the second
equation constant as a polynomial in the first coordinate. The first
equation is monic of degree two in that coordinate. -/
theorem diagonalQuadric_example_regular (k : Type u) [Field k] [CharZero k] :
    IsRegularQuadricPair (diagonalQuadric (fun _ => (1 : k)))
      (diagonalQuadric (fun i => (i.val : k))) := by
  classical
  let e := MvPolynomial.finSuccEquiv k 5
  let f := diagonalQuadric (fun _ => (1 : k))
  let g := diagonalQuadric (fun i => (i.val : k))
  let b : MvPolynomial (Fin 5) k := ∑ i, X i ^ 2
  let d : MvPolynomial (Fin 5) k := ∑ i, C (i.succ.val : k) * X i ^ 2
  have ef : e f.val = Polynomial.X ^ 2 + Polynomial.C b := by
    change e (∑ i : Fin 6, C (1 : k) * X i ^ 2) = _
    rw [Fin.sum_univ_succ]
    simp [b, e, map_sum, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  have eg : e g.val = Polynomial.C d := by
    change e (∑ i : Fin 6, C (i.val : k) * X i ^ 2) = _
    rw [Fin.sum_univ_succ]
    simp [d, e, map_sum, MvPolynomial.finSuccEquiv_apply]
  have d0 : d ≠ 0 := by
    intro h
    have he := congrArg (MvPolynomial.eval (Pi.single (0 : Fin 5) (1 : k))) h
    norm_num [d, Fin.sum_univ_succ, Pi.single_apply] at he
  have mf : (e f.val).Monic := ef.symm ▸ Polynomial.monic_X_pow_add_C b (by decide : 2 ≠ 0)
  apply quadrics_regular_of_relPrime f g
  · intro h
    exact mf.ne_zero ((congrArg e h).trans (map_zero e))
  · intro q hq hq'
    have hc := monic_relPrime_constant mf d0
    rw [← eg] at hc
    have hu := hc (map_dvd e hq) (map_dvd e hq')
    simpa using hu.map e.symm.toRingHom

/-- At a projective common zero of the two diagonal forms, at least two
nonzero coordinates remain after a chosen nonzero coordinate is omitted.
Their Jacobian minor is nonzero since the diagonal coefficients are distinct. -/
theorem diagonalQuadric_minor_coordinates {K : Type*} [CommRing K] [IsDomain K] (a x : Fin 6 → K)
    (distinct : Function.Injective a) (hf : ∑ i, x i ^ 2 = 0)
    (hg : ∑ i, a i * x i ^ 2 = 0) (j : Fin 6) (hj : x j ≠ 0) :
    ∃ p q : Fin 6, p ≠ j ∧ q ≠ j ∧ p ≠ q ∧
      (a q - a p) * x p * x q ≠ 0 := by
  classical
  obtain ⟨p, hp, hxp⟩ : ∃ p, p ≠ j ∧ x p ≠ 0 := by
    by_contra! all
    rw [Finset.sum_eq_single j (fun i _ h => by simp [all i h]) (by simp)] at hf
    exact (pow_ne_zero 2 hj) hf
  suffices ex : ∃ q, q ≠ j ∧ q ≠ p ∧ x q ≠ 0 by
    obtain ⟨q, hq, hqp, hxq⟩ := ex
    exact ⟨p, q, hp, hq, hqp.symm,
      mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (distinct.ne hqp)) hxp) hxq⟩
  by_contra! all
  have comb : ∑ i, (a i - a p) * x i ^ 2 = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, hg, mul_zero, sub_zero]
  rw [Finset.sum_eq_single j (fun i _ hij => by
    by_cases hip : i = p
    · simp [hip]
    · simp [all i hij hip]) (by simp)] at comb
  exact (mul_ne_zero (sub_ne_zero.mpr (distinct.ne hp.symm)) (pow_ne_zero 2 hj)) comb

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

/-- The chart coordinate ring of the simultaneous zero scheme uses the two
dehomogenizations of the supplied equations, also at a singular point. -/
theorem quadrics_chartKernel {k : Type u} [Field k] (F G : polyGrading k 5 2) (j : Fin 6) :
    let D := quadricIdeal k F ⊔ quadricIdeal k G
    RingHom.ker (chartPresentation D.subschemeι j) =
      Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G]) := by
  intro D
  let U : (AlgebraicGeometry.Proj (polyGrading k 5)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 5) (X j), isAffineOpen_basicOpen_X (R := k) j⟩
  let e := sectionsChartEquiv k j
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G])
  have eqn (T : polyGrading k 5 2) : (quadricIdeal k T).ideal U = Ideal.span {e (dehomCoeff k j T)} := by
    rw [← Scheme.IdealSheafData.ker_subschemeι (quadricIdeal k T), Scheme.Hom.ker_apply]
    exact ker_app_basicOpen_X_of_ker_eq_zeroScheme k T _ (Scheme.IdealSheafData.ker_subschemeι _) j
  have pair : Set.range ![dehomCoeff k j F, dehomCoeff k j G] =
      {dehomCoeff k j F, dehomCoeff k j G} := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> simp
    · rintro (rfl | hx)
      · exact ⟨0,rfl⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hx).symm⟩
  have ker : RingHom.ker (D.subschemeι.app U.1).hom = J.map e.toRingHom := by
    dsimp only [J]
    rw [← Scheme.Hom.ker_apply, Scheme.IdealSheafData.ker_subschemeι, Ideal.map_span, pair,
      Set.image_insert_eq, Set.image_singleton, Ideal.span_insert]
    exact congrArg₂ (· ⊔ ·) (eqn F) (eqn G)
  change (RingHom.ker (D.subschemeι.app U.1).hom).comap e.toRingHom = J
  rw [ker]
  exact Ideal.comap_map_of_bijective e.toRingHom e.bijective (I := J)

/-- Smoothness of these six explicit chart quotients gives smoothness of the
original scheme with its projection to the coefficient field. -/
theorem quadrics_smooth_of_chart_quotients {k : Type u} [Field k] (F G : polyGrading k 5 2)
    (smooth : ∀ j : Fin 6, Algebra.Smooth k
      (MvPolynomial (Fin 5) k ⧸ Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G]))) :
    let D := quadricIdeal k F ⊔ quadricIdeal k G
    Smooth (D.subschemeι ≫ projToSpecCoeff k 5) := by
  intro D
  let i := D.subschemeι
  refine HasRingHomProperty.of_iSup_eq_top (P := @Smooth) (Q := RingHom.Smooth)
    (fun j : Fin 6 => ⟨subschemeChart i j, isAffineOpen_subschemeChart i j⟩)
    (iSup_subschemeChart_eq_top i) fun j => ?_
  let ψ := ((i ≫ projToSpecCoeff k 5).appLE ⊤ (subschemeChart i j) le_top).hom
  let e := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  have comp : ψ.comp e.toRingHom = (chartPresentation i j).comp C := by
    ext r
    exact (chartPresentation_C i j r).symm
  let J := Ideal.span (Set.range ![dehomCoeff k j F, dehomCoeff k j G])
  have h : RingHom.Smooth ((chartPresentation i j).comp C) := by
    letI : Algebra k Γ(D.subscheme, subschemeChart i j) := ((chartPresentation i j).comp C).toAlgebra
    let eq : (MvPolynomial (Fin 5) k ⧸ J) ≃ₐ[k] Γ(D.subscheme, subschemeChart i j) :=
      { (Ideal.quotEquivOfEq (quadrics_chartKernel F G j).symm).trans
        (RingHom.quotientKerEquivOfSurjective (chartPresentation_surjective i j)) with
        commutes' := fun _ => rfl }
    letI := smooth j
    exact Algebra.Smooth.of_equiv eq
  have finish := RingHom.Smooth.respectsIso.2 (ψ.comp e.toRingHom) e.symm (comp ▸ h)
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext e.apply_symm_apply, RingHom.comp_id] at finish

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
universe u

namespace FanoThreefolds

private theorem diagonal_derivative {k : Type u} [Field k] (a : Fin 6 → k) (i : Fin 6) :
    pderiv i (diagonalQuadric a).val = C (a i) * (2 * X i) := by
  classical
  change pderiv i (∑ j, C (a j) * X j ^ 2) = _
  rw [map_sum, Finset.sum_eq_single i]
  · simp [pderiv_C_mul, pderiv_pow, pderiv_X]
  · intro b _ hb
    simp [pderiv_C_mul, pderiv_pow, pderiv_X, hb, Ne.symm hb]
  · simp

/-- At a domain-valued point of the diagonal affine chart, some two-by-two
Jacobian minor has nonzero value. -/
private theorem diagonal_chart_minor {k K : Type u} [Field k] [CommRing K] [IsDomain K]
    [CharZero K] (j : Fin 6) (φ : MvPolynomial (Fin 5) k →+* K) :
    let F := diagonalQuadric (fun _ => (1 : k))
    let G := diagonalQuadric (fun i => (i.val : k))
    let δ := dehomCoeff k j
    let v : Fin 2 → MvPolynomial (Fin 5) k := ![δ F, δ G]
    φ (v 0) = 0 → φ (v 1) = 0 →
      ∃ e : Fin 2 ↪ Fin 5, φ (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
        pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ≠ 0 := by
  classical
  intro F G δ v first second
  let σ : MvPolynomial (Fin 6) k →+* K := φ.comp δ
  let ψ : k →+* K := σ.comp C
  let x (i : Fin 6) := σ (X i)
  let a (i : Fin 6) := (i.val : K)
  have diag (b : Fin 6 → k) : σ (diagonalQuadric b).val = ∑ i, ψ (b i) * x i ^ 2 := by
    change σ (∑ i, C (b i) * X i ^ 2) = _
    simp only [map_sum, map_mul, map_pow] <;> rfl
  have hf : ∑ i, x i ^ 2 = 0 := by
    have h := (diag (fun _ => (1 : k))).symm.trans (show σ F.val = 0 from first)
    simpa only [map_one, one_mul] using h
  have hg : ∑ i, a i * x i ^ 2 = 0 := by
    have h := (diag (fun i => (i.val : k))).symm.trans (show σ G.val = 0 from second)
    simpa only [a, map_natCast] using h
  have hj : x j ≠ 0 := by
    change φ (dehomCoeff k j (X j)) ≠ 0
    rw [dehomCoeff_X_self, map_one]
    exact one_ne_zero
  obtain ⟨p, t, hp, ht, hpt, hn⟩ := diagonalQuadric_minor_coordinates a x
    (fun l m h => Fin.ext (Nat.cast_injective h)) hf hg j hj
  obtain ⟨b, rfl⟩ := (Fin.eq_self_or_eq_succAbove j p).resolve_left hp
  obtain ⟨c, rfl⟩ := (Fin.eq_self_or_eq_succAbove j t).resolve_left ht
  have bc : b ≠ c := fun eq => hpt (congrArg j.succAbove eq)
  let e : Fin 2 ↪ Fin 5 := ⟨![b,c], by
    intro l m h
    fin_cases l <;> fin_cases m <;> first | rfl | exact (bc h).elim | exact (bc h.symm).elim⟩
  have der (s : Fin 6 → k) (l : Fin 5) :
      φ (pderiv l (δ (diagonalQuadric s))) = ψ (s (j.succAbove l)) * (2 * x (j.succAbove l)) := by
    change φ (pderiv l (dehomCoeff k j (diagonalQuadric s).val)) = _
    rw [pderiv_dehomCoeff, diagonal_derivative]
    change σ (C _ * (2 * X _)) = _
    simp only [map_mul, map_ofNat] <;> rfl
  have dF (l : Fin 5) : φ (pderiv l (δ F)) = 2 * x (j.succAbove l) := by
    simpa only [map_one, one_mul] using der (fun _ => (1 : k)) l
  have dG (l : Fin 5) : φ (pderiv l (δ G)) = a (j.succAbove l) * (2 * x (j.succAbove l)) := by
    simpa only [a, map_natCast] using der (fun i => (i.val : k)) l
  refine ⟨e, fun zero => ?_⟩
  change φ (pderiv b (δ F) * pderiv c (δ G) - pderiv b (δ G) * pderiv c (δ F)) = 0 at zero
  simp only [map_sub, map_mul, dF, dG] at zero
  apply mul_ne_zero (by norm_num : (4 : K) ≠ 0) hn
  linear_combination zero

private theorem diagonal_chart_smooth (k : Type u) [Field k] [CharZero k] (j : Fin 6) :
    let F := diagonalQuadric (fun _ => (1:k))
    let G := diagonalQuadric (fun i => (i.val:k))
    Algebra.Smooth k (MvPolynomial (Fin 5) k ⧸ Ideal.span
      (Set.range ![dehomCoeff k j F, dehomCoeff k j G])) := by
  classical
  intro F G
  let v : Fin 2 → MvPolynomial (Fin 5) k := ![dehomCoeff k j F, dehomCoeff k j G]
  let I := Ideal.span (Set.range v)
  apply smooth_quotient_of_two_jacobian_minors v
  intro q
  let K := (MvPolynomial (Fin 5) k ⧸ I) ⧸ q.asIdeal
  let φ : MvPolynomial (Fin 5) k →+* K := (Ideal.Quotient.mk q.asIdeal).comp (Ideal.Quotient.mk I)
  letI : CharZero K := charZero_of_injective_ringHom (φ.comp C).injective
  have hv (l : Fin 2) : φ (v l) = 0 := by
    change Ideal.Quotient.mk q.asIdeal (Ideal.Quotient.mk I (v l)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self l)), map_zero]
  have minor : φ (v 0) = 0 → φ (v 1) = 0 →
      ∃ e : Fin 2 ↪ Fin 5, φ (pderiv (e 0) (v 0) * pderiv (e 1) (v 1) -
        pderiv (e 0) (v 1) * pderiv (e 1) (v 0)) ≠ 0 :=
    diagonal_chart_minor (k := k) (K := K) (j := j) (φ := φ)
  obtain ⟨e, he⟩ := minor (hv 0) (hv 1)
  exact ⟨e, fun h => he (Ideal.Quotient.eq_zero_iff_mem.mpr h)⟩

/-- The diagonal pencil with coefficients 0 through 5 gives a smooth, nonempty
scheme-theoretic complete intersection over the original field. -/
theorem smoothTwoQuadricsExistenceStatement_proved : SmoothTwoQuadricsExistenceStatement.{u} := by
  intro k _ _ _
  let F := diagonalQuadric (fun _ => (1:k))
  let G := diagonalQuadric (fun i => (i.val:k))
  let reg := diagonalQuadric_example_regular k
  let D := quadricIdeal k F ⊔ quadricIdeal k G
  letI : ConnectedSpace D.subscheme := quadrics_supplied_connected D.subschemeι F G reg
    (Scheme.IdealSheafData.ker_subschemeι D)
  have pt : Nonempty D.subscheme := ConnectedSpace.toNonempty
  exact ⟨F, G, reg, pt, quadrics_smooth_of_chart_quotients F G (diagonal_chart_smooth k)⟩

end FanoThreefolds

end
