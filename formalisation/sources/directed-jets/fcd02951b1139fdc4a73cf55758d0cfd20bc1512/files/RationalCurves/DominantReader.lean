import RationalCurves.AffineTestPoints
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties

/-! A dominant affine test map reads the coordinate ring on a
nonempty reduced chart injectively. -/
open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.AffinePoint
noncomputable section
set_option backward.isDefEq.respectTransparency false

theorem dominant_read {R : Type u} [CommRing R] {Y : Scheme.{u}} [IsIntegral Y]
    {U : Y.Opens} (hU : IsAffineOpen U) (g : space R ⟶ Y) [IsDominant g]
    (hg : ⊤ ≤ g ⁻¹ᵁ U) : Function.Injective (read g hg) := by
  let r := read g hg
  have h : IsDominant (Spec.map (CommRingCat.ofHom r) ≫ hU.fromSpec) := by
    change IsDominant (point hU (read g hg))
    rw [point_read]
    infer_instance
  have hh := IsDominant.of_comp_of_isOpenImmersion (Spec.map (CommRingCat.ofHom r)) hU.fromSpec
  have hd : DenseRange (PrimeSpectrum.comap r) := hh.1
  have e := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical r).mp hd
  have hn : nilradical Γ(Y,U) = ⊥ := nilradical_eq_bot_iff.mpr inferInstance
  rw [hn] at e
  exact (RingHom.injective_iff_ker_eq_bot r).mpr (bot_unique e)

end
end RationalCurves.AffinePoint
