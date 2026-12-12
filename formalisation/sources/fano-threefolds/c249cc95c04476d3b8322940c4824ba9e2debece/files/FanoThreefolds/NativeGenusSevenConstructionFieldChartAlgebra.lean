import FanoThreefolds.NativeGenusSevenConstructionOrthogonalGraphs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix
open scoped Matrix

namespace FanoThreefolds.PanelE.GenusSeven.Orthogonal

theorem isotropic_left {R : Type*} [CommRing R] (D : Matrix (Fin 5) (Fin 5) R)
    (M : Matrix (Fin 5) (Fin 10) R) (h : TotallyIsotropic M) : TotallyIsotropic (D * M) :=
  fun w => (congrArg splitNorm (Matrix.vecMul_vecMul w D M).symm).trans (h _)

/-- Changing coefficient rings preserves evaluation of the split quadratic form
on every row vector. -/
theorem splitNorm_row_change_ring {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin 5) (Fin 10) R) (w : Fin 5 → R) :
    φ (splitNorm (w ᵥ* M)) = splitNorm ((φ ∘ w) ᵥ* M.map φ) := by
  change φ (∑ j, (w ᵥ* M) (e j) * (w ᵥ* M) (f j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (φ.map_mul _ _).trans (congrArg₂ (· * ·)
    (φ.map_vecMul M w (e j)) (φ.map_vecMul M w (f j)))

theorem isotropic_change_ring {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (M : Matrix (Fin 5) (Fin 10) R) :
    TotallyIsotropic (M.map φ.toRingHom) ↔ TotallyIsotropic M := by
  constructor
  · intro h w
    apply φ.injective
    exact (splitNorm_row_change_ring φ.toRingHom M w).trans
      ((h (φ ∘ w)).trans φ.map_zero.symm)
  · intro h v
    let w : Fin 5 → R := φ.symm ∘ v
    have hw : φ ∘ w = v := funext fun j => φ.apply_symm_apply (v j)
    exact (congrArg (fun a => splitNorm (a ᵥ* M.map φ.toRingHom)) hw).symm.trans
      ((splitNorm_row_change_ring φ.toRingHom M w).symm.trans
        ((congrArg φ (h w)).trans φ.map_zero))

/-- The unit pivot condition for a chart is invariant under a ring isomorphism,
including when the coefficient ring is the section ring on a field-valued point. -/
theorem isUnit_minor_change_ring {R S : Type*} [CommRing R] [CommRing S]
    (φ : R ≃+* S) (M : Matrix (Fin 5) (Fin 10) R) (c : Fin 5 ↪ Fin 10) :
    IsUnit (((M.map φ.toRingHom).submatrix id c).det) ↔ IsUnit ((M.submatrix id c).det) := by
  have det_eq : ((M.map φ.toRingHom).submatrix id c).det = φ (M.submatrix id c).det :=
    (φ.toRingHom.map_det (M.submatrix id c)).symm
  rw [det_eq]
  exact isUnit_map_of_leftInverse (f := φ) φ.symm φ.left_inv

end FanoThreefolds.PanelE.GenusSeven.Orthogonal
