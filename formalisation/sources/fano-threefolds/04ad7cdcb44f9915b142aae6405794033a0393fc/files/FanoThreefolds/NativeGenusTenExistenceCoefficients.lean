import FanoThreefolds.NativeGenusTenExistenceTarget
import StacksFrontier.RingTheory.Smooth.JacobianCriterion

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Existence
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coefficientPoint_mem_basicOpen (a : Index → K) (p : MvPolynomial Index k) :
    coefficientPoint k a (IsLocalRing.closedPoint K) ∈
      (PrimeSpectrum.basicOpen p : (Space k).Opens) ↔ aeval a p ≠ 0 := by
  let f := MvPolynomial.eval₂Hom (algebraMap k K) a
  change p ∉ (PrimeSpectrum.comap f (IsLocalRing.closedPoint K)).asIdeal ↔ _
  rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  change ¬ f p ∈ IsLocalRing.maximalIdeal K ↔ f p ≠ 0
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_iff_ne_zero]

theorem rows_coeff (a : Index → K) (i : Fin 2) (j : Fin 14) :
    (rows a i).val.coeff (Finsupp.single j 1) = a (i,j) := by
  classical
  simp [rows, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]

/-- On this basic open the first two coordinate columns already separate the two rows. -/
def firstMinor : MvPolynomial Index k :=
  X (0,0) * X (1,1) - X (0,1) * X (1,0)

theorem firstMinor_ne_zero : firstMinor k ≠ 0 := by
  let a : Index → k := fun j => if j = (0,0) ∨ j = (1,1) then 1 else 0
  intro h
  have bad := congrArg (MvPolynomial.eval a) h
  simp [firstMinor, a] at bad

theorem rows_independent (a : Index → K) (h : aeval a (firstMinor k) ≠ 0) :
    LinearIndependent K (rows a) := by
  let M : Matrix (Fin 2) (Fin 2) K := Matrix.of fun i j => a (i, Fin.castAdd 12 j)
  have hn : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [firstMinor, map_sub, map_mul, aeval_X] at h
    exact h
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : Matrix.vecMul c M = 0 := by
    funext j
    have v := congrArg (fun p : polyGrading K 13 1 =>
      p.val.coeff (Finsupp.single (Fin.castAdd 12 j) 1)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul, smul_eq_mul, ZeroMemClass.coe_zero, MvPolynomial.coeff_zero,
      rows_coeff] at v
    simpa [M, Matrix.vecMul, dotProduct] using v
  exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hn hz)

end
end FanoThreefolds.PanelE.GenusTen.Existence
