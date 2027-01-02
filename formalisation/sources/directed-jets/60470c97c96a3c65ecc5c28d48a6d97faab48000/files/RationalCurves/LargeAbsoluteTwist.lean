import RationalCurves.AffinePole
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks0892

/-! Start with a sufficiently large ample twist, preserving the actual
line bundles at each stage of subtraction. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3600

variable {X : Scheme.{u}} (L H : X.Modules) [L.IsLineBundle] [H.IsLineBundle]

abbrev plusLine (p : ℕ) := Scheme.Modules.tensor L (tensorPow H p)

theorem large_absolute (hH : IsAmple H) : ∃ p : ℕ, IsAmple (plusLine L H p) := by
  have ha : ∀ V : X.affineOpens, IsAmple
      ((Scheme.Modules.pullback ((𝟙 X) ⁻¹ᵁ V.1).ι).obj L) := by
    intro V
    have : IsAffine ((𝟙 X) ⁻¹ᵁ V.1).toScheme := by
      change IsAffineOpen ((𝟙 X) ⁻¹ᵁ V.1)
      exact V.2
    exact affine_ample _
  obtain ⟨p,hp⟩ := exists_isAmple_tensor_pullback_tensorPow (𝟙 X) L H ha hH
  exact ⟨p,IsAmple.of_iso (tensorCongrRightIso L ((pullbackId X).app _)) (hp p le_rfl)⟩

def plus_next (p : ℕ) : Scheme.Modules.tensor (plusLine L H p) H ≅ plusLine L H (p+1) :=
  tensorAssocIso _ _ _

variable {K : Type u} [Field K] [X.Over (Spec (CommRingCat.of K))]

theorem plus_test (hH : IsAmple H) {b : ℤ} (w : Tests K L H b) (p : ℕ) :
    Tests K (plusLine L H p) H b := by
  intro Y _ _ _ _ i _ _ hY
  change _ ≤ CurveDegree.along (CurveDegree.asCurve K Y) hY.le i (Scheme.Modules.tensor L (tensorPow H p))
  rw [CurveDegree.along_tensor,CurveDegree.along_pow]
  exact (w Y i hY).trans (le_add_of_nonneg_right
    (mul_nonneg (Int.natCast_nonneg p) (CurveDegree.along_ample _ _ _ _ hH)))

end
end RationalCurves.Positivity
