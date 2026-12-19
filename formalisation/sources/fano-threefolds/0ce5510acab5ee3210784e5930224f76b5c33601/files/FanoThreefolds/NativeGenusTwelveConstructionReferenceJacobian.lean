import FanoThreefolds.APIGenusEightConstructionUnit13
import FanoThreefolds.PanelBGrassmannianTangentCuts
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpen
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open AlgebraicGeometry CategoryTheory Opposite
open FanoThreefolds.PanelE.API20261208.GenusEight.Frame (topForm topForm_wedge)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section

variable {R : Type*} [CommRing R]

/-- Partial derivative with respect to u of the q-chart defining equation. -/
def delta (u v w : R) : R := 1 + 2 * w * (v - 2 * w * u)

/-- The v,w,d coordinates on q, expressed in b,v,w on p with z = 1/w. -/
def exchange (x : Fin 3 → R) (z : R) : Fin 3 → R :=
  ![-x 1 * z, z, (x 0 + x 0) * x 1 - x 2 * (x 2 * x 0 - x 1 * x 1) -
    (x 0 + x 0) * z * (x 0 + x 0)]

def jacobian (x : Fin 3 → R) (z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, -z, x 1 * z ^ 2;
     0, 0, -(z ^ 2);
     2 * x 1 - x 2 ^ 2 - 8 * x 0 * z, 2 * x 0 + 2 * x 2 * x 1,
       -(2 * x 2 * x 0) + x 1 ^ 2 + 4 * x 0 ^ 2 * z ^ 2]

theorem exchange_deriv {K M : Type*} [CommRing K] [Algebra K R] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation K R M) (x : Fin 3 → R) (z : R)
    (inv : z * x 2 = 1) (i : Fin 3) :
    D (exchange x z i) = ∑ b, jacobian x z i b • D (x b) := by
  have dz : D z = -(z ^ 2) • D (x 2) := D.leibniz_of_mul_eq_one inv
  fin_cases i <;>
    simp [exchange,jacobian,Fin.sum_univ_succ,D.leibniz,dz,smul_add,smul_neg,smul_smul] <;>
    module

theorem exchange_det (x : Fin 3 → R) (z : R) (inv : z * x 2 = 1) :
    (jacobian x z).det = z * (-delta (-2 * x 0 * z) (-x 1 * z) z) := by
  simp [Matrix.det_fin_three,jacobian,delta]
  <;> linear_combination -z * (z * x 2 + 1) * inv

/-- The q-volume dv ∧ dw ∧ dd is the p-volume times the reciprocal pivot
and minus the u-derivative of the hypersurface equation. -/
theorem exchange_volume {X S : Scheme.{u}} (f : X ⟶ S) {U : X.Opens} (ha : IsAffineOpen U)
    (x : Fin 3 → Γ(X,U)) (z : Γ(X,U)) (inv : z * x 2 = 1) :
    topForm f (exchange x z) =
      (z * (-delta (-2 * x 0 * z) (-x 1 * z) z)) • topForm f x := by
  letI := Scheme.Hom.isQuasicoherent_relativeDifferentials f
  let e := Stacks.AffineExteriorPower.affineOpenExteriorPowerΓIso (Scheme.Hom.relativeDifferentials f)
    ha (Scheme.Modules.isExteriorAlgebra_exteriorAlgebra _) 3
  apply e.toLinearEquiv.injective
  rw [map_smul]
  change e.hom.hom _ = _ • e.hom.hom _
  rw [topForm_wedge,topForm_wedge]
  let V := (⊤ : S.Opens)
  let r := f.appLE V U le_top
  letI := r.hom.toAlgebra
  letI := Module.compHom (Γ(Scheme.Hom.relativeDifferentials f,U)) r.hom
  let D : Derivation Γ(S,V) Γ(X,U) (Γ(Scheme.Hom.relativeDifferentials f,U)) :=
    Stacks.AlgebraicGeometry.AffineDifferentials.sectionsDerivation f V U le_top
  let a := exteriorPower.ιMulti (M := Γ(Scheme.Hom.relativeDifferentials f,U)) Γ(X,U) 3
  change a (fun i => D (exchange x z i)) =
    (z * (-delta (-2 * x 0 * z) (-x 1 * z) z)) • a (fun i => D (x i))
  simp_rw [exchange_deriv D x z inv]
  rw [PanelB.alternating_matrix_rows,exchange_det x z inv]

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
