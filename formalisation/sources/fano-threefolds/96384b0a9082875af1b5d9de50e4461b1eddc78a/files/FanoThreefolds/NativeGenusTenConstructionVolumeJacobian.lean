import FanoThreefolds.NativeGenusTenConstructionExchange
import FanoThreefolds.APIGenusEightConstructionUnit13
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Module

open AlgebraicGeometry CategoryTheory Opposite
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_wedge)
namespace FanoThreefolds.PanelE.GenusTen.Adjacent
variable {R : Type*} [CommRing R]

/-- Rows in the adapted order j, i, f, h, e. -/
def jacobian (x : Fin 5 → R) (z : R) : Matrix (Fin 5) (Fin 5) R :=
  ![![-(z ^ 2), 0, 0, 0, 0],
    ![-(z ^ 2 * x 1), z, 0, 0, 0],
    ![-(z ^ 2 * x 1 ^ 2), 2 * z * x 1, -1, 0, 0],
    ![-(z ^ 2 * x 3), 0, 0, z, 0],
    ![x 4 - z ^ 2 * x 1 ^ 3, -2 * x 2 + 3 * z * x 1 ^ 2, -2 * x 1, 1, x 0]]

theorem derivative {K M : Type*} [CommRing K] [Algebra K R] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation K R M) (x : Fin 5 → R) (z : R)
    (inv : z * x 0 = 1) (i : Fin 5) :
    D (exchange x z i) = ∑ b, jacobian x z i b • D (x b) := by
  have dz : D z = -(z ^ 2) • D (x 0) := D.leibniz_of_mul_eq_one inv
  fin_cases i <;>
    simp [exchange, jacobian, Fin.sum_univ_succ, D.leibniz, dz, smul_add, smul_neg, smul_smul] <;>
    module

theorem triangular (x : Fin 5 → R) (z : R) : (jacobian x z).IsLowerTriangular := by
  intro i j hij
  change i.val < j.val at hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij (by decide)

theorem determinant (x : Fin 5 → R) (z : R) (inv : z * x 0 = 1) :
    (jacobian x z).det = z ^ 3 := by
  calc
    _ = ∏ i, jacobian x z i i := Matrix.det_of_isLowerTriangular _ (triangular x z)
    _ = z ^ 3 * (z * x 0) := by simp [Fin.prod_univ_succ, jacobian] <;> ring
    _ = z ^ 3 := by rw [inv, mul_one]

/-- The exchange multiplies the exterior product of the five relative
differentials by the cube of the reciprocal pivot. -/
theorem volume {X S : Scheme} (s : X ⟶ S) {U : X.Opens} (ha : IsAffineOpen U)
    (x : Fin 5 → Γ(X,U)) (z : Γ(X,U)) (inv : z * x 0 = 1) :
    topForm s (exchange x z) = z ^ 3 • topForm s x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials s
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials s)
    ha (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 5
  apply e.toLinearEquiv.injective
  rw [map_smul]
  change e.hom.hom _ = _ • e.hom.hom _
  rw [topForm_wedge, topForm_wedge]
  let V := (⊤ : S.Opens)
  let r := s.appLE V U le_top
  letI := r.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials s,U)) r.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials s,U)) :=
    Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation s V U le_top
  let a := exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials s,U)) Γ(X,U) 5
  change a (fun i => D (exchange x z i)) = z ^ 3 • a (fun i => D (x i))
  simp_rw [derivative D x z inv]
  rw [PanelB.alternating_matrix_rows, determinant x z inv]

end FanoThreefolds.PanelE.GenusTen.Adjacent
