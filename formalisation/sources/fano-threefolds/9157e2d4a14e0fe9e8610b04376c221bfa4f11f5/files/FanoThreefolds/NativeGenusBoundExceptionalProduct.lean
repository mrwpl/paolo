import MMP.AlgebraicGeometry.Resolution.Blowup.SmoothFibreTwist
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.Transport

/-! A framed conormal sheaf identifies the entire exceptional divisor with a
product, compatibly with the exceptional ideal and the projection to the centre. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.RelativeProj Stacks.AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Threefold.Resolution
  (projectiveBundleBaseChangeTwistOneIso bundlePresentationIsoTwistOneIso)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Conic

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

set_option maxHeartbeats 500000 in
theorem framed_bundle_product (q : X ⟶ Spec (.of k)) (C : X.Modules)
    [SheafOfModules.IsQuasicoherent C] (n : ℕ)
    (frame : C ≅ SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (n + 1)))) :
    ∃ r : projectiveBundle X C ⟶ AlgebraicGeometry.Proj (polyGrading k n),
      IsPullback (projectiveBundleToBase X C) r q (projToSpecCoeff k n) ∧
      Nonempty (Situation.twistSheaf (symmetricSituationOfQuasicoherent X C) 1 ≅
        (Scheme.Modules.pullback r).obj
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1)) := by
  have : (SheafOfModules.free (R := (Spec (CommRingCat.of k)).ringCatSheaf)
      (ULift.{u} (Fin (n + 1)))).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free _
  obtain ⟨θ, hθ, ⟨β⟩⟩ := Stacks.ProjectiveBundleFibre.exists_iso_freeProjectiveBundle k n
  let F := SheafOfModules.free (R := (Spec (CommRingCat.of k)).ringCatSheaf)
    (ULift.{u} (Fin (n + 1)))
  let hF : C ≅ (Scheme.Modules.pullback q).obj F :=
    frame ≪≫ (Scheme.Modules.pullbackFreeIso q _).symm
  let B := bundlePresentationIso F
  let ψ := θ ≪≫ B
  let bc := projectiveBundleBaseChange q F C hF
  let r := bc ≫ ψ.inv
  have hψ : ψ.hom ≫ projectiveBundleToBase _ F = projToSpecCoeff k n :=
    (Category.assoc _ _ _).trans ((congrArg (fun b => θ.hom ≫ b)
      (bundlePresentationIso_hom_comp_toBase F)).trans hθ)
  refine ⟨r, ?_, ⟨?_⟩⟩
  · refine (isPullback_projectiveBundleToBase_baseChange q F C hF).of_iso
      (Iso.refl _) (Iso.refl _) ψ.symm (Iso.refl _) (by simp) (by simp [r, bc]) (by simp) ?_
    rw [Iso.refl_hom, Category.comp_id]
    exact ψ.eq_inv_comp.mpr hψ
  · have comp : bc = r ≫ ψ.hom := by simp [r]
    exact (projectiveBundleBaseChangeTwistOneIso q F C hF).symm ≪≫
      (Scheme.Modules.pullbackCongr comp).app _ ≪≫
      ((Scheme.Modules.pullbackComp r ψ.hom).app _).symm ≪≫
      (Scheme.Modules.pullback r).mapIso
        (((Scheme.Modules.pullbackComp θ.hom B.hom).app _).symm ≪≫
          (Scheme.Modules.pullback θ.hom).mapIso
            (bundlePresentationIsoTwistOneIso F) ≪≫ β)

theorem exceptional_product (s : Y ⟶ Spec (.of k)) (I : Y.IdealSheafData)
    [Smooth s] [Smooth (I.subschemeι ≫ s)] (n : ℕ)
    (frame : Stacks.Conormal.conormalSheafDegreeOne I.subschemeι ≅
      SheafOfModules.free (R := I.subscheme.ringCatSheaf) (ULift.{u} (Fin (n + 1)))) :
    ∃ r : (exceptionalIdeal I).subscheme ⟶ AlgebraicGeometry.Proj (polyGrading k n),
      IsPullback (exceptionalSubschemeMap I) r (I.subschemeι ≫ s) (projToSpecCoeff k n) ∧
      Nonempty ((Scheme.Modules.pullback (exceptionalIdeal I).subschemeι).obj
          (exceptionalIdealModule I) ≅
        (Scheme.Modules.pullback r).obj
          (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading k n) 1)) := by
  obtain ⟨p, sq, ⟨tw⟩⟩ := framed_bundle_product (I.subschemeι ≫ s)
    (Stacks.Conormal.conormalSheafDegreeOne I.subschemeι) n frame
  let δ := exceptionalDivisorIsoProjectiveBundle s I
  refine ⟨δ.hom ≫ p, ?_, ⟨?_⟩⟩
  · refine sq.of_iso δ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_
      (by simp) (by simp) (by simp)
    rw [Iso.refl_hom, Category.comp_id]
    exact δ.eq_inv_comp.mpr (exceptionalDivisorIsoProjectiveBundle_hom_toCentre s I)
  · exact (exceptionalTwistOneIso s I).symm ≪≫
      (Scheme.Modules.pullback δ.hom).mapIso tw ≪≫
      (Scheme.Modules.pullbackComp δ.hom p).app _

end FanoThreefolds.PanelE.GenusBound.Conic
