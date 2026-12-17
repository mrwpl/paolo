import DelPezzo.QuadricMarkedCoordinates
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u
namespace DelPezzo.QuadricGeneric
open QuadricMarkedCoordinates

noncomputable section
variable (k : Type u) [Field k]

abbrev R := MvPolynomial (Fin 2) k
abbrev F := FractionRing (R k)

def z : F k := algebraMap (R k) (F k) (X 0)
def w : F k := algebraMap (R k) (F k) (X 1)

theorem z_ne : z k ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (R k) (F k))).2 (X_ne_zero _)
theorem w_ne : w k ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (R k) (F k))).2 (X_ne_zero _)

/-- Parameters on the five affine charts at the common function-field point [z:w:1]. -/
def parameters : Fin 5 → Fin 2 → F k :=
  ![![(z k)⁻¹, z k / w k], ![w k / z k, (w k)⁻¹], ![(z k)⁻¹, w k],
    ![z k, (w k)⁻¹], ![z k, w k]]

def evaluation (i : Fin 5) : R k →ₐ[k] F k := aeval (parameters k i)

def test (i : Fin 5) : Spec (.of (F k)) ⟶ Spec (.of (R k)) :=
  Spec.map (CommRingCat.ofHom (evaluation k i).toRingHom)

private def scaleX : Fin 5 → (F k)ˣ :=
  let a := Units.mk0 (z k) (z_ne k)
  ![a,a,a,1,1]
private def scaleY : Fin 5 → (F k)ˣ :=
  let b := Units.mk0 (w k) (w_ne k)
  ![b,b,1,b,1]
private def scalePlane : Fin 5 → (F k)ˣ :=
  let a := Units.mk0 (z k) (z_ne k)
  let b := Units.mk0 (w k) (w_ne k)
  ![b,a,a,b,1]

private theorem scaleX_coords (i : Fin 5) (j : Fin 2) :
    (![z k, 1] : Fin 2 → F k) j = (scaleX k i : F k) * evaluation k i (xTuple k i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [xTuple, scaleX, evaluation, parameters, z_ne k, w_ne k] <;> field_simp [z_ne k, w_ne k] <;> ring

private theorem scaleY_coords (i : Fin 5) (j : Fin 2) :
    (![w k, 1] : Fin 2 → F k) j = (scaleY k i : F k) * evaluation k i (yTuple k i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [yTuple, scaleY, evaluation, parameters, z_ne k, w_ne k] <;> field_simp [z_ne k, w_ne k] <;> ring

private theorem scalePlane_coords (i : Fin 5) (j : Fin 3) :
    (![z k, w k, 1] : Fin 3 → F k) j = (scalePlane k i : F k) * evaluation k i (planeTuple k i j) := by
  fin_cases i <;> fin_cases j <;>
    simp [planeTuple, scalePlane, evaluation, parameters, z_ne k, w_ne k] <;>
    field_simp [z_ne k, w_ne k] <;> ring

theorem test_xMap (i : Fin 5) : test k i ≫ xMap k i =
    QuadricCoordinates.point k ![z k, 1] 1 (by simp) := by
  unfold test xMap
  rw [QuadricCoordinates.specMap_point]
  exact QuadricCoordinates.point_scale k _ _ _ _ _ _ (scaleX k i) (scaleX_coords k i)

theorem test_yMap (i : Fin 5) : test k i ≫ yMap k i =
    QuadricCoordinates.point k ![w k, 1] 1 (by simp) := by
  unfold test yMap
  rw [QuadricCoordinates.specMap_point]
  exact QuadricCoordinates.point_scale k _ _ _ _ _ _ (scaleY k i) (scaleY_coords k i)

theorem test_planeMap (i : Fin 5) : test k i ≫ planeMap k i =
    QuadricCoordinates.point k ![z k, w k, 1] 2 (by simp) := by
  unfold test planeMap
  rw [QuadricCoordinates.specMap_point]
  exact QuadricCoordinates.point_scale k _ _ _ _ _ _ (scalePlane k i) (scalePlane_coords k i)

theorem test_last_dominant : IsDominant (test k 4) := by
  have he : (evaluation k 4).toRingHom = algebraMap (R k) (F k) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change (evaluation k 4) (algebraMap k (R k) r) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k (R k) (F k)]
      rfl
    · intro i; fin_cases i <;> simp [evaluation, parameters, z, w]
  constructor
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (evaluation k 4).toRingHom).mpr
  rw [he, (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective (R k) (F k))]
  exact bot_le

end
end DelPezzo.QuadricGeneric
