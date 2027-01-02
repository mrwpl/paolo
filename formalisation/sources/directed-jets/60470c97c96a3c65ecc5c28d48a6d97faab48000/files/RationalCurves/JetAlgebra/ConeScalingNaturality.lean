import MiyaokaMori.AlgebraicGeometry.Morphisms.ConeScalingAction

/-! Naturality of actual scalar multiplication on the chosen cone. The
proof reuses the pinned generic totalSpaceHomEquiv section-naturality
calculation (Apache-2.0) and cancels the actual closed cone immersion. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem cone_scale_precomp {K : Type u} [Field K] {C : Scheme.{u}}
    [C.Over (Spec (CommRingCat.of K))] (A : C.Modules) [A.IsLineBundle]
    (N : ℕ) {ι : Type u} (deg : ι → ℕ) (F : ι → MvPolynomial (Fin (N+1)) K)
    (hF : ∀ i, (F i).IsHomogeneous (deg i))
    {W Y : Scheme.{u}} (j : Y ⟶ W) (v : Γ(W,⊤)ˣ)
    (g : W ⟶ (twistedAffineCone A N deg F hF).left) :
    j ≫ twistedAffineCone.scale A N deg F hF v g =
      twistedAffineCone.scale A N deg F hF (Units.map j.appTop.hom.toMonoidHom v) (j ≫ g) := by
  apply (cancel_mono (twistedAffineCone.ι A N deg F hF)).1
  rw [Category.assoc, twistedAffineCone.scale_comp_ι, twistedAffineCone.scale_comp_ι]
  dsimp only [twistedAffineCone.scaleTot]
  exact Scheme.totalSpaceHomEquiv_symm_smul_comp_left (Scheme.Modules.pow A (N+1))
    (Over.mk (g ≫ (twistedAffineCone A N deg F hF).hom)) j (v : Γ(W,⊤))
    (Over.homMk (g ≫ twistedAffineCone.ι A N deg F hF) (Category.assoc _ _ _))
    ((j ≫ g) ≫ (twistedAffineCone A N deg F hF).hom) (Category.assoc _ _ _).symm
    ((j ≫ g) ≫ twistedAffineCone.ι A N deg F hF) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _) (↑(Units.map j.appTop.hom.toMonoidHom v)) rfl

end
end RationalCurves.JetAlgebra
