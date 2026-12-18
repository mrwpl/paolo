import FanoThreefolds.NativeGenusSevenExistenceModel
import StacksFrontier.RingTheory.Smooth.JacobianCriterion

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
universe u

namespace FanoThreefolds.PanelE.GenusSeven.Existence
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

abbrev Coeff (k : Type u) [CommRing k] := MvPolynomial Index k

def specialize (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) : Coeff k →+* K :=
  MvPolynomial.eval₂Hom (algebraMap k K) fun a => (L a.1).val.coeff (Finsupp.single a.2 1)

/-- An actual homogeneous row with prescribed sixteen scalar coefficients. -/
def coefficientRow {R : Type u} [CommRing R] (v : Fin 16 → R) : polyGrading R 15 1 :=
  ⟨∑ j : Fin 16, C (v j) * X j,
    IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X _ j⟩

theorem coefficientRow_coeff {K : Type u} [Field K] (v : Fin 16 → K) (j : Fin 16) :
    (coefficientRow v).val.coeff (Finsupp.single j 1) = v j := by
  classical
  change (∑ a : Fin 16, C (v a) * X a).coeff _ = _
  rw [coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro a _ ne
    simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0), ne, Ne.symm ne]
  · simp

/-- Evaluating all 112 variables agrees with the morphism attached to the
corresponding homogeneous rows, over the original coefficient field. -/
theorem coefficientPoint_of_rows (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (a : Index → K) :
    coefficientPoint k (fun i => coefficientRow (fun j => a (i,j))) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) a)) := by
  unfold coefficientPoint
  apply congrArg (fun v : Index → K =>
    Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k K) v)))
  funext p
  exact coefficientRow_coeff (fun j => a (p.1,j)) p.2

def minor (k : Type u) [CommRing k] (e : Fin 7 ↪ Fin 16) : Coeff k :=
  (Matrix.of fun i j : Fin 7 => (X (i, e j) : Coeff k)).det

def independentOpen (k : Type u) [CommRing k] : (Space k).Opens :=
  ⨆ e : Fin 7 ↪ Fin 16, PrimeSpectrum.basicOpen (minor k e)

theorem coefficientPoint_mem_basicOpen (k : Type u) [Field k] {K : Type u}
    [Field K] [Algebra k K] (L : Fin 7 → Form K) (r : Coeff k) :
    coefficientPoint k L (IsLocalRing.closedPoint K) ∈
      (PrimeSpectrum.basicOpen r : (Space k).Opens) ↔ specialize k L r ≠ 0 := by
  change r ∉ (PrimeSpectrum.comap (specialize k L) (IsLocalRing.closedPoint K)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ specialize k L r ∈ IsLocalRing.maximalIdeal K ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem specialize_minor (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (L : Fin 7 → Form K) (e : Fin 7 ↪ Fin 16) :
    specialize k L (minor k e) =
      (Matrix.of fun i j : Fin 7 => (L i).val.coeff (Finsupp.single (e j) 1)).det := by
  rw [minor, RingHom.map_det]
  congr 1
  ext i j
  simp [specialize]

private theorem off_linear_support {K : Type u} [Field K] (l : Form K)
    (v : Fin 16 →₀ ℕ) (h : ¬ ∃ j : Fin 16, Finsupp.single j 1 = v) :
    l.val.coeff v = 0 := by
  by_contra hn
  have degree := (show l.val.IsHomogeneous 1 from l.2).degree_eq_sum_deg_support
    (mem_support_iff.mpr hn)
  obtain ⟨j, hj⟩ := (Finsupp.sum_eq_one_iff v).mp degree.symm
  exact h ⟨j, hj.symm⟩

theorem linear_expand {K : Type u} [Field K] (l : Form K) :
    ∑ j : Fin 16, C (l.val.coeff (Finsupp.single j 1)) * X j = l.val := by
  classical
  apply MvPolynomial.ext
  intro v
  rw [coeff_sum]
  by_cases hv : ∃ j : Fin 16, Finsupp.single j 1 = v
  · obtain ⟨j, rfl⟩ := hv
    simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
  · have different (j : Fin 16) : Finsupp.single j 1 ≠ v := fun h => hv ⟨j, h⟩
    simp [coeff_C_mul, coeff_X, different, off_linear_support l v hv]

theorem coefficientPoint_mem_independentOpen (k : Type u) [Field k] {K : Type u}
    [Field K] [Algebra k K] (L : Fin 7 → Form K) :
    coefficientPoint k L (IsLocalRing.closedPoint K) ∈ independentOpen k ↔
      LinearIndependent K L := by
  classical
  let M : Matrix (Fin 16) (Fin 7) K := fun j i => (L i).val.coeff (Finsupp.single j 1)
  constructor
  · intro mem
    obtain ⟨e, he⟩ := Opens.mem_iSup.mp mem
    have hn := (coefficientPoint_mem_basicOpen k L _).mp he
    rw [specialize_minor] at hn
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    have mulZero : Matrix.vecMul c
        (Matrix.of fun i j : Fin 7 => (L i).val.coeff (Finsupp.single (e j) 1)) = 0 := by
      funext j
      have v := congrArg (fun p : Form K => p.val.coeff (Finsupp.single (e j) 1)) hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero] at v
      simpa [Matrix.vecMul, dotProduct] using v
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hn mulZero)
  · intro h
    have inj : ∀ c : Fin 7 → K, M.mulVec c = 0 → c = 0 := by
      intro c hc
      have van : ∑ i, c i • L i = 0 := by
        apply Subtype.ext
        apply MvPolynomial.ext
        intro v
        simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero]
        change _ = (0 : K)
        by_cases hv : ∃ j : Fin 16, Finsupp.single j 1 = v
        · obtain ⟨j, rfl⟩ := hv
          have eqn := congrFun hc j
          simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply] at eqn
          rw [← eqn]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · exact Finset.sum_eq_zero fun i _ => by rw [off_linear_support (L i) v hv, mul_zero]
      exact funext (Fintype.linearIndependent_iff.mp h c van)
    obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot'.mpr inj)
    let N := LinearMap.toMatrix' g
    have inv : N * M = 1 := by
      simpa only [N, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id]
        using congrArg LinearMap.toMatrix' hg
    obtain ⟨e, he⟩ := Stacks.Smooth.JacobianCriterion.exists_isUnit_det_submatrix_of_mul_eq_one
      M N inv
    apply Opens.mem_iSup.mpr
    refine ⟨e, (coefficientPoint_mem_basicOpen k L _).mpr ?_⟩
    rw [specialize_minor]
    have eqn : (Matrix.of fun i j : Fin 7 => (L i).val.coeff (Finsupp.single (e j) 1)) =
        (M.submatrix e id).transpose := by ext i j; rfl
    rw [eqn, Matrix.det_transpose]
    exact he.ne_zero

end
end FanoThreefolds.PanelE.GenusSeven.Existence
