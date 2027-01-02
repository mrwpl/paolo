import RationalCurves.SerreDiagonal
import MiyaokaMori.AlgebraicGeometry.Modules.LineBundle.SectionRestrictionSequenceBase
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafHPrimeSections
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafCohomologyTopIso
import MiyaokaMori.AlgebraicGeometry.Modules.Ample.Stacks0c4k_IsAmplePullbackIso

/-! Lift an actual global section of the restricted line bundle
across a closed immersion. The ideal need not be invertible. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600

open SectionRestrictionSequenceAux
variable {X : Scheme.{u}} (I : X.IdealSheafData) (M : X.Modules) [M.IsLineBundle]

theorem lift_top {S : ShortComplex X.Modules} (hS : S.ShortExact) (h : Acyclic S.X₁) :
    Function.Surjective (S.g.app ⊤) := by
  haveI := h 1 one_pos
  exact surjective_sections_of_hPrime_one S hS ⊤
    (Sheaf.H'TopAddEquivOpens S.X₁.toAddCommGrpSheaf 1).toEquiv.subsingleton

theorem lift_restriction (h : Acyclic (Scheme.Modules.tensor I.toModules M)) :
    ∀ t : Γ((Scheme.Modules.pullback I.subschemeι).obj M,⊤),
      ∃ s : Γ(M,⊤), sectionPullbackAlong I.subschemeι s = t := by
  have ht : Acyclic (M ⊗ kernel (unitHom I)) :=
    h.iso (tensorIsoTensorObj _ _ ≪≫ β_ _ _)
  have sur := lift_top (shortExact_whiskerLeft_kernel_unit M I) ht
  let e := unitTensorPushforwardIso M I
  intro t
  let v : Γ((Scheme.Modules.pushforward I.subschemeι).obj
      ((Scheme.Modules.pullback I.subschemeι).obj M),⊤) := t
  obtain ⟨u,hu⟩ := sur (e.inv.app ⊤ v)
  change (M ◁ unitHom I).app ⊤ u = e.inv.app ⊤ v at hu
  refine ⟨(ρ_ M).hom.app ⊤ u,?_⟩
  change (adjUnit I M).app ⊤ ((ρ_ M).hom.app ⊤ u) = v
  rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,
    ← whiskerLeft_unit_comp_unitTensorPushforwardIso_hom,
    Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,hu]
  change e.hom.app ⊤ (e.inv.app ⊤ v) = v
  rw [← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app,Iso.inv_hom_id]
  rfl

end
end RationalCurves.Positivity
