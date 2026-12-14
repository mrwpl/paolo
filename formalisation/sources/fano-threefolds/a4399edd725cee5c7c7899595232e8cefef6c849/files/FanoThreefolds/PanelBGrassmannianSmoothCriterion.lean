import FanoThreefolds.PanelBPluckerFrame
import FanoThreefolds.PanelBLinearSectionCharts
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

section
open MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker

/-- The ten minors of the normalized matrix in the specified 01 chart. -/
def chartPluckerPoint {R : Type*} [CommRing R] (x : Fin 6 → R) : Fin 10 → R :=
  ![1,x 0,x 1,x 2,x 3,x 4,x 5,x 0*x 4-x 1*x 3,x 0*x 5-x 2*x 3,x 1*x 5-x 2*x 4]
end FanoThreefolds.PanelB
end

section
open MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker

def formValue {R : Type*} [CommRing R] (a p : Fin 10 → R) : R := ∑ j, a j * p j

theorem formValue_chartPluckerPoint {R : Type*} [CommRing R] (a : Fin 10 → R) (x : Fin 6 → R) :
    formValue a (chartPluckerPoint x) = pivot01Value a x := by
  simp [formValue,chartPluckerPoint,pivot01Value,Fin.sum_univ_succ] <;> ring
theorem chartPluckerPoint_coords {R : Type*} [CommRing R] (p : Fin 10 → R) (h : p 0 = 1)
    (q : ∀ i, five p i = 0) :
    chartPluckerPoint ![p 1,p 2,p 3,p 4,p 5,p 6] = p := by
  have h0 := q 0
  have h1 := q 1
  have h2 := q 2
  simp [five,h] at h0 h1 h2
  funext i
  fin_cases i <;> simp [chartPluckerPoint,h] <;>
    first | linear_combination -h0 | linear_combination -h1 | linear_combination -h2

def skewProduct {R : Type*} [CommRing R] (p a : Fin 10 → R) : Matrix (Fin 5) (Fin 5) R :=
  entries p * entries a

private def criticalRows {R : Type*} [CommRing R] (x : Fin 6 → R) (v : R) (g : Fin 6 → R) :
    Matrix (Fin 5) (Fin 5) R :=
  let a := ![-v+x 3*g 3+x 4*g 4+x 5*g 5,-x 0*g 3-x 1*g 4-x 2*g 5,g 3,g 4,g 5]
  let b := ![-x 3*g 0-x 4*g 1-x 5*g 2,-v+x 0*g 0+x 1*g 1+x 2*g 2,-g 0,-g 1,-g 2]
  ![a,b,fun j => -x 3*a j+x 0*b j,fun j => -x 4*a j+x 1*b j,fun j => -x 5*a j+x 2*b j]

set_option maxHeartbeats 800000 in
private theorem chartProduct_eq {R : Type*} [CommRing R] (x : Fin 6 → R) (a : Fin 10 → R) :
    skewProduct (chartPluckerPoint x) a = criticalRows x (pivot01Value a x) (pivot01Gradient a x) := by
  ext i j
  rw [skewProduct,Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [criticalRows,chartPluckerPoint,pivot01Value,
      pivot01Gradient,entries,Fin.sum_univ_succ] <;> ring

/-- A projective point and a hyperplane satisfy the intrinsic conormal equation exactly when the
affine equation and its six derivatives vanish. The matrix calculation also works over rings. -/
theorem skewProduct_chart_iff {R : Type*} [CommRing R] (x : Fin 6 → R) (a : Fin 10 → R) :
    skewProduct (chartPluckerPoint x) a = 0 ↔ pivot01Value a x = 0 ∧ pivot01Gradient a x = 0 := by
  rw [chartProduct_eq]
  constructor
  · intro h
    have entry (i j : Fin 5) := congrFun (congrFun h i) j
    have hg : pivot01Gradient a x = 0 := by
      funext i
      fin_cases i
      · simpa [criticalRows] using entry 1 2
      · simpa [criticalRows] using entry 1 3
      · simpa [criticalRows] using entry 1 4
      · simpa [criticalRows] using entry 0 2
      · simpa [criticalRows] using entry 0 3
      · simpa [criticalRows] using entry 0 4
    exact ⟨by simpa [criticalRows,hg] using entry 0 0,hg⟩
  · rintro ⟨v,g⟩
    rw [v,g]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [criticalRows]

theorem skewProduct_permute {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 5)) (p a : Fin 10 → R) :
    skewProduct (permutePairCoordinates e p) (permutePairCoordinates e a) =
      (skewProduct p a).submatrix e e := by
  ext i j
  simp only [skewProduct,Matrix.submatrix_apply,Matrix.mul_apply,entries_permutePairCoordinates]
  exact Equiv.sum_comp e (fun w => entries p (e i) w * entries a w (e j))

theorem entries_scale {R : Type*} [CommRing R] (z : R) (p : Fin 10 → R) (i j : Fin 5) :
    entries (fun b => z*p b) i j = z*entries p i j := by
  fin_cases i <;> fin_cases j <;> simp [entries]

theorem five_scale {R : Type*} [CommRing R] (z : R) (p : Fin 10 → R) (i : Fin 5) :
    five (fun b => z*p b) i = z^2*five p i := by
  fin_cases i <;> simp [five] <;> ring

theorem skewProduct_scale {R : Type*} [CommRing R] (z : R) (p a : Fin 10 → R) (i j : Fin 5) :
    skewProduct (fun b => z*p b) a i j = z*skewProduct p a i j := by
  simp [skewProduct,Matrix.mul_apply,entries_scale,Finset.mul_sum,mul_assoc]
theorem exists_nonsingularMinor_iff {k : Type u} [Field k] {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I (Fin 3) k) :
    (∃ e : Fin 3 ↪ I, (M.submatrix e id).det ≠ 0) ↔ ∀ t : Fin 3 → k, M.mulVec t = 0 → t = 0 := by
  classical
  constructor
  · rintro ⟨e,h⟩ t hz
    let A := M.submatrix e id
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr h)
    apply Matrix.mulVec_injective_of_isUnit hu
    ext i
    simpa [A,Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun hz (e i)
  · intro inj
    obtain ⟨g,hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr inj)
    let N := LinearMap.toMatrix' g
    have h : N * M = 1 := by
      simpa only [N,LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id] using
        congrArg (fun f : (Fin 3 → k) →ₗ[k] (Fin 3 → k) => LinearMap.toMatrix' f) hg
    obtain ⟨e,he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one M N h
    exact ⟨e,he.ne_zero⟩

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
universe u
namespace FanoThreefolds.PanelB

private theorem eq_three_of_bounds (d : WithBot ℕ∞) (lo : 6 ≤ d + 3) (hi : d ≤ 3) :
    d = 3 := by
  have hbot : d ≠ ⊥ := by rintro rfl; simp at lo
  lift d to ℕ∞ using hbot with e
  have hi' : e ≤ 3 := WithBot.coe_le_coe.mp hi
  have lo' : 6 ≤ e + 3 := WithBot.coe_le_coe.mp lo
  have htop : e ≠ ⊤ := by rintro rfl; simp at hi'
  lift e to ℕ using htop with n
  have h₁ : n ≤ 3 := by exact_mod_cast hi'
  have h₂ : 6 ≤ n + 3 := by exact_mod_cast lo'
  have he : n = 3 := by omega
  subst n
  rfl

/-- Every nonempty chart of the global three-dimensional section has dimension three:
any maximal ideal of affine six-space containing the three equations has height six. -/
theorem affineThreeCut_dimension {k : Type u} [Field k] (f : Fin 3 → MvPolynomial (Fin 6) k)
    (nonempty : Nontrivial (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)))
    (upper : ringKrullDim (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)) ≤ 3) :
    ringKrullDim (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)) = 3 := by
  obtain ⟨m, hm, inc⟩ := Ideal.exists_le_maximal _ (Ideal.Quotient.nontrivial_iff.mp nonempty)
  letI : m.IsMaximal := hm
  have h := Ideal.height_le_ringKrullDim_quotient_add_encard (p := m) (Set.range f)
    (Ideal.span_le.mp inc)
  have hcard : (Set.range f).encard ≤ 3 := by
    simpa [Set.image_univ,ENat.card_eq_coe_natCard] using Set.encard_image_le f Set.univ
  rw [Stacks.MvPolynomial.height_eq_natCard_of_isMaximal k (Fin 6) m] at h
  apply eq_three_of_bounds _ _ upper
  norm_num at h
  exact h.trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr hcard))

private theorem affineThreeCut_fiber_dimension {k : Type u} [Field k]
    (f : Fin 3 → MvPolynomial (Fin 6) k) (upper : ringKrullDim
      (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)) ≤ 3)
    (p : Ideal k) [p.IsPrime] :
    let A := MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)
    Nontrivial (p.Fiber A) → ringKrullDim (p.Fiber A) + Nat.card (Fin 3) = Nat.card (Fin 6) := by
  intro A nonzero
  have hp : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right (Ideal.IsPrime.ne_top ‹_›)
  subst p
  let e := AlgEquiv.ofBijective (Algebra.ofId k ((⊥ : Ideal k).ResidueField))
    ⟨(algebraMap k _).injective, Ideal.algebraMap_residueField_surjective ⊥⟩
  let E : (⊥ : Ideal k).Fiber A ≃ₐ[k] A :=
    (Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid k _)
  letI : Nontrivial ((⊥ : Ideal k).Fiber A) := nonzero
  have nt : Nontrivial A := E.toRingEquiv.injective.nontrivial
  rw [ringKrullDim_eq_of_ringEquiv E.toRingEquiv,affineThreeCut_dimension f nt upper]
  norm_num

/-- Smoothness of a nonempty, dimension-at-most-three chart forces a nonzero Jacobian minor
at each actual ground-field zero of the supplied three equations. -/
theorem affineThreeCut_exists_minor_of_smooth {k : Type u} [Field k]
    (f : Fin 3 → MvPolynomial (Fin 6) k)
    (hs : Algebra.Smooth k (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)))
    (upper : ringKrullDim (MvPolynomial (Fin 6) k ⧸ Ideal.span (Set.range f)) ≤ 3)
    (x : Fin 6 → k) (hx : ∀ i, eval x (f i) = 0) :
    ∃ e : Fin 3 ↪ Fin 6, (Matrix.of fun a b : Fin 3 => eval x (pderiv (e a) (f b))).det ≠ 0 := by
  classical
  let I := Ideal.span (Set.range f)
  let A := MvPolynomial (Fin 6) k ⧸ I
  letI : Algebra.Smooth k A := hs
  let P : Algebra.Presentation k A (Fin 6) (Fin 3) := Algebra.Presentation.naive (v := f)
  let φ : A →+* k := Ideal.Quotient.lift I (eval x)
    (fun _ h => RingHom.mem_ker.mp ((Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact RingHom.mem_ker.mpr (hx i)) : I ≤ RingHom.ker (eval x)) h))
  let q := RingHom.ker φ
  letI : q.IsPrime := RingHom.ker_isPrime φ
  obtain ⟨e,he⟩ := (P.isSmoothAt_iff_exists_jacobian_notMem (affineThreeCut_fiber_dimension f upper)
    q).1 (inferInstance : Algebra.IsSmoothAt k q)
  have quotient (g : MvPolynomial (Fin 6) k) : algebraMap P.Ring A g = Ideal.Quotient.mk I g := by
    rw [Algebra.Generators.algebraMap_apply]
    have ev : (aeval P.val : MvPolynomial (Fin 6) k →ₐ[k] A) = Ideal.Quotient.mkₐ k I := by
      apply algHom_ext
      intro j
      simp [P,Algebra.Presentation.naive,Algebra.Generators.naive_val] <;> rfl
    exact DFunLike.congr_fun ev g
  let E := Algebra.PreSubmersivePresentation.mk P e e.injective
  have jac : E.jacobian = Ideal.Quotient.mk I ((Matrix.of fun a b : Fin 3 =>
      pderiv (e a) (f b)).det) := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,quotient]
    apply congrArg (Ideal.Quotient.mk I)
    apply congrArg Matrix.det
    ext a b
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply]
    rfl
  refine ⟨e, fun h => he (show E.jacobian ∈ q from ?_)⟩
  rw [jac]
  apply RingHom.mem_ker.mpr
  change eval x ((Matrix.of fun a b : Fin 3 => pderiv (e a) (f b)).det) = 0
  rw [RingHom.map_det]
  exact h

/-- The scheme-smoothness and dimension hypotheses of the exact parameter statement give
the reverse Jacobian test on every one of its affine presentations. -/
theorem sixSection_minor_of_smoothExpected {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (hc : IsSmoothExpectedSection k c) (j : Fin 10) :
    let f := fun i : Fin 3 => pivot01Equation
      (permutePairCoordinates (pivotPermutation j) (fun b => c (i,b)))
    ∀ x : Fin 6 → k, (∀ i, eval x (f i) = 0) →
      ∃ e : Fin 3 ↪ Fin 6, (Matrix.of fun a b : Fin 3 => eval x (pderiv (e a) (f b))).det ≠ 0 := by
  intro f
  let d := (linearSectionIdeal k (coefficientLinearForms k c)).subschemeι
  let U := subschemeChart d j
  let s := d ≫ projToSpecCoeff k 9
  letI : Smooth s := hc.2.1
  let ψ := (s.appLE ⊤ U le_top).hom
  let γ : k ≃+* Γ(Spec (.of k),⊤) := (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  let E := sixSectionChartEquiv c j
  have structureMap : E.symm.toRingHom.comp (ψ.comp γ.toRingHom) = algebraMap k (SixSectionRing c j) := by
    ext a
    change E.symm (ψ (γ a)) = algebraMap k (SixSectionRing c j) a
    apply E.injective
    rw [RingEquiv.apply_symm_apply]
    exact (chartPresentation_C d j a).symm.trans (sixSectionChartEquiv_algebraMap c j a).symm
  have smoothRing := RingHom.Smooth.respectsIso.1 _ E.symm (RingHom.Smooth.respectsIso.2 _ γ
    (s.smooth_appLE (isAffineOpen_top _) (isAffineOpen_subschemeChart d j) le_top))
  rw [structureMap,RingHom.smooth_algebraMap] at smoothRing
  have bound : ringKrullDim (SixSectionRing c j) ≤ 3 := by
    rw [ringKrullDim_eq_of_ringEquiv E,← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have hu := (isAffineOpen_subschemeChart d j).isoSpec.hom.homeomorph
    change topologicalKrullDim (Spec Γ(_,U)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ hu.isHomeomorph]
    exact U.isOpen.isOpenEmbedding_subtypeVal.isInducing.topologicalKrullDim_le.trans hc.2.2.le
  exact affineThreeCut_exists_minor_of_smooth f smoothRing bound

end FanoThreefolds.PanelB
end

section
section
open AlgebraicGeometry MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker
def EverySectionPointRegular {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) : Prop :=
  ∀ p : Fin 10 → k, p ≠ 0 → (∀ i, five p i = 0) →
    (∀ i : Fin 3, formValue (fun j => c (i,j)) p = 0) →
    ∀ t : Fin 3 → k, skewProduct p (netCombination c t) = 0 → t = 0
end FanoThreefolds.PanelB
end
section
open AlgebraicGeometry CategoryTheory MvPolynomial
universe u
namespace FanoThreefolds.PanelB
open Plucker

private abbrev localizedNet {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (j : Fin 10)
    (v : Fin 3 × Fin 10) := permutePairCoordinates (pivotPermutation j) (fun b => c (v.1,b)) v.2

def netGradientMatrix {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (x : Fin 6 → k) :
    Matrix (Fin 6) (Fin 3) k := fun j i => pivot01Gradient (fun b => c (i,b)) x j

private theorem gradient_submatrix {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (x : Fin 6 → k) (e : Fin 3 ↪ Fin 6) :
    (netGradientMatrix c x).submatrix e id = Matrix.of (fun a b : Fin 3 =>
      eval x (pderiv (e a) (pivot01Equation (fun j => c (b,j))))) := by
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.of_apply,id_eq,netGradientMatrix,pivot01Equation_eval_pderiv]

theorem netGradientMatrix_mulVec {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k)
    (x : Fin 6 → k) (t : Fin 3 → k) :
    (netGradientMatrix c x).mulVec t = pivot01Gradient (netCombination c t) x := by
  funext i
  fin_cases i <;> simp [netGradientMatrix,Matrix.mulVec,dotProduct,netCombination,pivot01Gradient,
    Fin.sum_univ_succ] <;> ring

theorem netValue_sum {k : Type u} [Field k] (c : Fin 3 × Fin 10 → k) (x : Fin 6 → k)
    (t : Fin 3 → k) :
    pivot01Value (netCombination c t) x = ∑ i, t i * pivot01Value (fun b => c (i,b)) x := by
  simp [netCombination,pivot01Value,Fin.sum_univ_succ] <;> ring

theorem skewProduct_permute_zero {R : Type*} [CommRing R] (e : Equiv.Perm (Fin 5))
    (p a : Fin 10 → R) :
    skewProduct (permutePairCoordinates e p) (permutePairCoordinates e a) = 0 ↔
      skewProduct p a = 0 := by
  rw [skewProduct_permute]
  constructor
  · intro h
    ext i j
    simpa [Matrix.submatrix_apply] using congrFun (congrFun h (e.symm i)) (e.symm j)
  · rintro h
    rw [h]
    rfl
theorem normalizedChartWitness {k : Type u} [Field k] {p : Fin 10 → k}
    (eqs : ∀ i, five p i = 0) (j : Fin 10) (unit : p j ≠ 0) :
    ∃ x : Fin 6 → k, chartPluckerPoint x =
      (fun b => (p j)⁻¹ * permutePairCoordinates (pivotPermutation j) p b) := by
  let q := fun b => (p j)⁻¹ * permutePairCoordinates (pivotPermutation j) p b
  have q0 : q 0 = 1 := by simp [q,pivotPermutation_coordinate,unit]
  have zero := (five_permutePairCoordinates_iff (pivotPermutation j) p).2 eqs
  have qfive (i : Fin 5) : five q i = 0 := by rw [show five q i = _ from five_scale _ _ i,zero,mul_zero]
  exact ⟨![q 1,q 2,q 3,q 4,q 5,q 6],chartPluckerPoint_coords q q0 qfive⟩

theorem everyPointRegular_of_smoothExpectedSection {k : Type u} [Field k]
    (c : Fin 3 × Fin 10 → k) (smooth : IsSmoothExpectedSection k c) : EverySectionPointRegular c := by
  classical
  intro p nonzero eqs forms t critical
  obtain ⟨j,hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra! zero
    exact nonzero (funext zero)
  obtain ⟨x,hx⟩ := normalizedChartWitness eqs j hj
  let e := pivotPermutation j
  have scale (a : Fin 10 → k) : formValue (permutePairCoordinates e a) (chartPluckerPoint x) =
      (p j)⁻¹ * formValue a p := by
    rw [hx]
    unfold formValue
    rw [← pivotPermutation_formPair j a p,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have onChart (i : Fin 3) :
      eval x (pivot01Equation (fun b => localizedNet c j (i,b))) = 0 := by
    rw [pivot01Equation_eval,← formValue_chartPluckerPoint]
    change formValue (permutePairCoordinates e (fun b => c (i,b))) (chartPluckerPoint x) = 0
    rw [scale,forms,mul_zero]
  have cutCritical : skewProduct (chartPluckerPoint x) (netCombination (localizedNet c j) t) = 0 := by
    rw [hx,show netCombination (localizedNet c j) t = permutePairCoordinates e (netCombination c t)
      from netCombination_permutePairCoordinates e c t]
    have h := (skewProduct_permute_zero e p (netCombination c t)).2 critical
    ext a b
    rw [skewProduct_scale,h]
    simp
  obtain ⟨f,hf⟩ := sixSection_minor_of_smoothExpected c smooth j x onChart
  have hminor : ((netGradientMatrix (localizedNet c j) x).submatrix f id).det ≠ 0 := by
    exact (congrArg Matrix.det (gradient_submatrix (localizedNet c j) x f)).trans_ne hf
  apply (exists_nonsingularMinor_iff _).1 ⟨f,hminor⟩ t
  exact (netGradientMatrix_mulVec _ _ _).trans ((skewProduct_chart_iff _ _).1 cutCritical).2
end FanoThreefolds.PanelB
end
end

