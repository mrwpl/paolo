import Negativity.FiniteMapDegreeSemanticUniformizerTransport
import Negativity.NormalCurveDVR

/-! Every nonzero rational function on a normal curve has, at a
codimension-one point, an actual local expression as a stalk unit times
an integer power of a uniformizer. Inseparable residue extensions play
no role in this local factorization. -/

noncomputable section

open AlgebraicGeometry Order

namespace Negativity

universe u

theorem normalCurve_functionField_exists_local_uniformizer_decomposition
    (B : Scheme.{u}) [IsIntegral B] [IsNoetherian B]
    (hB : Order.krullDim B = 1)
    (hnormal : ∀ y : B, IsIntegrallyClosed (B.presheaf.stalk y))
    (y : B) (hy : coheight y = 1)
    (h : B.functionField) (hh : h ≠ 0) :
    ∃ π : B.presheaf.stalk y,
      IsLocalRing.maximalIdeal (B.presheaf.stalk y) = Ideal.span {π} ∧
      π ≠ 0 ∧
      ∃ n : ℤ, ∃ v : (B.presheaf.stalk y)ˣ,
        h = v • (algebraMap (B.presheaf.stalk y) B.functionField π) ^ n := by
  letI : IsDiscreteValuationRing (B.presheaf.stalk y) :=
    normalCurve_stalk_isDVR B hB hnormal y hy
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible
    (B.presheaf.stalk y)
  obtain ⟨n, v, hv⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
      hπ hh
  exact ⟨π, hπ.maximalIdeal_eq, hπ.ne_zero, n, v, hv⟩

end Negativity
