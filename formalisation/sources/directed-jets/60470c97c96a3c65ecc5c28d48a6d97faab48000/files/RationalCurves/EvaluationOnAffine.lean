import RationalCurves.AtlasTwistSections
import MiyaokaMori.AlgebraicGeometry.Proj.Twist.RelativeProjEvaluation
import MiyaokaMori.AlgebraicGeometry.Modules.QuasiCoherent.AffineTildeAdjunction

/-! Transport the section calculation through the actual affine
chart of a relative Proj, with the adjunction unit in the
definition of the evaluation map. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Opposite
open AlgebraicGeometry.Scheme.relativeProj
universe u
namespace RationalCurves.ProjectiveSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

variable {X Y : Scheme.{u}} (S : X.GradedQCAlgebra) (m : ℕ) (U : X.affineOpens)

theorem unit_bijective (e : X ≅ Y) (G : Y.Modules) (V : Y.Opens) :
    Function.Bijective (((pullbackPushforwardAdjunction e.hom).unit.app G).app V).hom := by
  have := AffineTilde.isEquivalence_pullback_hom e
  have hu : IsIso ((pullbackPushforwardAdjunction e.hom).unit.app G) := by infer_instance
  have := Scheme.Modules.Hom.isIso_iff_isIso_app.mp hu V
  exact ConcreteCategory.bijective_of_isIso _

theorem app_bijective {F G : X.Modules} (e : F ⟶ G) [IsIso e] (V : X.Opens) :
    Function.Bijective (e.app V).hom := by
  have := Scheme.Modules.Hom.isIso_iff_isIso_app.mp (inferInstance : IsIso e) V
  exact ConcreteCategory.bijective_of_isIso _

theorem restrict_bijective (F : X.Modules) {V W : X.Opens} (h : V ≤ W) (e : V = W) :
    Function.Bijective (F.presheaf.map (homOfLE h).op).hom := by
  subst W
  have : IsIso (homOfLE h) := by change IsIso (𝟙 V); infer_instance
  exact ConcreteCategory.bijective_of_isIso _

theorem grading_bijective : Function.Bijective (S.sectionsOf U.1 m) :=
  (S.sectionsPieceEquivGrading U.1 m).bijective

theorem local_bijective
    (h : Function.Bijective (fun z : S.sectionsGrading U.1 m =>
      Proj.twistSection (S.sectionsGrading U.1) z.1 z.2)) :
    Function.Bijective (evaluationLocal S m U) := by
  let φ := (affineIso S U).hom
  let V := (Scheme.relativeProj S).hom ⁻¹ᵁ U.1
  let G := Proj.twist (S.sectionsGrading U.1) (m : ℤ)
  have eq : V = V.ι ''ᵁ (φ ⁻¹ᵁ ⊤) := by
    rw [Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top]
  have b := h.comp (grading_bijective S m U)
  have c := (unit_bijective (affineIso S U) G ⊤).comp b
  have d := (app_bijective (twistAffineIso S U (m : ℤ)).inv (φ ⁻¹ᵁ ⊤)).comp c
  exact (restrict_bijective (twist S (m : ℤ)) (evaluationLocal_le S U) eq).comp d

end
end RationalCurves.ProjectiveSections
