import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeTangentPullbackIso
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.OmegaPullbackMap
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.RelativeDifferentialsLocallyFree
import MiyaokaMori.AlgebraicGeometry.Modules.OmegaFiniteType
import MiyaokaMori.AlgebraicGeometry.Modules.Dual.DualPullbackCommute

/-! Actual tangent-sheaf comparisons needed to identify the two cone
presentations. Open restriction is obtained by factoring an open immersion
through its image; smooth Cartesian base change uses the proved cotangent
base-change isomorphism and finite locally free duality. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem tangent_open_pullback {W Z B : Scheme.{u}} (j : W ⟶ Z) [IsOpenImmersion j] (p : Z ⟶ B) :
    Nonempty ((Scheme.Modules.pullback j).obj (relativeTangent p) ≅ relativeTangent (j ≫ p)) := by
  obtain ⟨a⟩ := relativeTangent_restrict_open j.opensRange p
  obtain ⟨b⟩ := relativeTangent_pullback_of_isIso j.isoOpensRange.hom (j.opensRange.ι ≫ p)
  exact ⟨(pullbackCongr (Scheme.Hom.isoOpensRange_hom_ι j).symm).app _ ≪≫
    (pullbackComp j.isoOpensRange.hom j.opensRange.ι).symm.app _ ≪≫
    (Scheme.Modules.pullback j.isoOpensRange.hom).mapIso a ≪≫ b ≪≫
    relativeTangent_congr (by rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι])⟩

theorem tangent_smooth_baseChange {W Z B B' : Scheme.{u}} (g : W ⟶ Z) (p : Z ⟶ B)
    (q : W ⟶ B') (b : B' ⟶ B) (h : IsPullback g q p b) [Smooth p] :
    Nonempty ((Scheme.Modules.pullback g).obj (relativeTangent p) ≅ relativeTangent q) := by
  have := isLocallyFree_omega_of_smooth p
  have := Omega_isFiniteType p
  obtain ⟨d⟩ := dual_pullback g (Omega p)
  have := Omega.pullbackMap_isIso_of_isPullback g p q b h
  exact ⟨d.symm ≪≫ moduleSheafDualIso (asIso (Omega.pullbackMap g p q b h.w)).symm⟩

end
end RationalCurves.JetAlgebra
