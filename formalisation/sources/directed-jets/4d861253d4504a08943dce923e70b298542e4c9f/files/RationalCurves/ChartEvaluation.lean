import RationalCurves.SquareOnSections

/-! Pull the relative twist to a Proj chart given by a graded
map. Evaluation of a section of the graded piece sends its
homogeneous polynomial to its image under that very graded map. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
universe u
namespace RationalCurves.OnChart
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3300

variable {X Y Z J : Scheme.{u}} {M N : X.Modules}

open Scheme.relativeProj MiyaokaMori.WeightedJets.ProjTwisting
variable (S : X.GradedQCAlgebra) (U : X.affineOpens)
  {B τ : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
  {ℬ : ℕ → τ} [GradedRing ℬ] (F : S.sectionsGrading U.1 →+*ᵍ ℬ)
  (hF : HomogeneousIdeal.irrelevant ℬ ≤
    (HomogeneousIdeal.irrelevant (S.sectionsGrading U.1)).map F)
  (m : ℕ)

abbrev baseOpen := (Scheme.relativeProj S).hom ⁻¹ᵁ U.1

theorem value (x : Γ(S.part m,U.1))
    (p : (S.toGradedAffineAlgebra.projChart (Scheme.affineSite U) ⁻¹ᵁ baseOpen S U :
      (Proj (S.toGradedAffineAlgebra.grading (Scheme.affineSite U))).Opens)) :
    ((twistπSite S (m : ℤ) (Scheme.affineSite U) |>.app (baseOpen S U)
        (evaluationLocal S m U x) : sectionsSubmodule (S.toGradedAffineAlgebra.grading (Scheme.affineSite U)) (m : ℤ)
          (S.toGradedAffineAlgebra.projChart (Scheme.affineSite U) ⁻¹ᵁ baseOpen S U))).1 p =
      Localization.mk (S.sectionsOf U.1 m x).1 1 := by
  have h := twistπ_app_res_evaluationLocal S m U (le_refl (Scheme.affineSite U))
    (le_refl (baseOpen S U)) x p
  rw [S.toGradedAffineAlgebra.restrictGraded_refl] at h
  have he : (twist S (m : ℤ)).presheaf.map (homOfLE (le_refl (baseOpen S U))).op
      (evaluationLocal S m U x) = evaluationLocal S m U x := res_self _ _
  rw [he] at h
  exact h

variable (a : Proj ℬ ⟶ (Scheme.relativeProj S).left)
  (ha : Proj.map F hF ≫ S.toGradedAffineAlgebra.projChart (Scheme.affineSite U) = a)

def cutTwist : twist S (m : ℤ) ⟶ (pushforward a).obj (Proj.twist ℬ (m : ℤ)) :=
  twistπSite S (m : ℤ) (Scheme.affineSite U) ≫
    Proj.twistPushTransition F hF (m : ℤ) _ a ha

theorem cut_value (b : ⊤ ≤ a ⁻¹ᵁ baseOpen S U) (x : Γ(S.part m,U.1)) :
    (Proj.twist ℬ (m : ℤ)).res b
        ((cutTwist S U F hF m a ha).app (baseOpen S U) (evaluationLocal S m U x)) =
      Proj.twistSection ℬ (F (S.sectionsOf U.1 m x).1) (F.map_mem (S.sectionsOf U.1 m x).2) := by
  apply Subtype.ext
  funext z
  exact Proj.twistPushTransition_apply_of_val F hF (m : ℤ) (S.sectionsOf U.1 m x).1
    _ a ha (baseOpen S U) _ (value S U m x) ⟨z.1,b z.2⟩

end
end RationalCurves.OnChart
