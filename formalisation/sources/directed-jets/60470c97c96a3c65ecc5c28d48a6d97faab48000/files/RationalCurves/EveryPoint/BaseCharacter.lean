import RationalCurves.EveryPoint.PrimeCharacter
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.FunctionField

/-! Compatibility of the homogeneous lift with the actual generic
map to the curve. Work at the stalk on the affine-base chart. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4800

open Scheme.relativeProj

variable {C Z : Scheme.{u}} (S : C.GradedQCAlgebra) (V : C.affineOpens)
    (j : Z ⟶ (Scheme.relativeProj S).left) [IsClosedImmersion j] [IsIntegral Z]

theorem lift_relative (hz : (j ≫ (Scheme.relativeProj S).hom) (genericPoint Z) ∈ V.1) :
    let z := genericPoint Z
    let p := (affineIso S V).hom ⟨j z,hz⟩
    ∃ (E : Type u) (_ : Field E) (ρ : Z.functionField →+* E) (χ : S.sectionsRing V.1 →+* E),
      (∀ a, χ a = 0 ↔ a ∈ p.asHomogeneousIdeal) ∧
      ∀ a : Γ(C,V.1), χ (S.sectionsUnitHom V.1 a) =
        ρ (Z.presheaf.germ ((j ≫ (Scheme.relativeProj S).hom) ⁻¹ᵁ V.1) z hz
          ((j ≫ (Scheme.relativeProj S).hom).app V.1 a)) := by
  intro z p
  let T := Scheme.relativeProj S
  let U := T.hom ⁻¹ᵁ V.1
  let y : U.toScheme := ⟨j z,hz⟩
  let q := (affineIso S V).hom
  let t := U.ι.stalkMap y
  let φ := q.stalkMap y ≫ inv t ≫ j.stalkMap z
  have hs : Function.Surjective φ.hom :=
    (j.stalkMap_surjective z).comp
      ((ConcreteCategory.bijective_of_isIso (inv t)).2.comp (q.stalkMap_surjective y))
  obtain ⟨E,hE,ρ,χ,hχ,ha⟩ := lift_stalk (S.sectionsGrading V.1) p φ.hom hs
  refine ⟨E,hE,ρ,χ,hχ,fun a => ?_⟩
  have eq : q.app ⊤ (Proj.zeroToGlobal (S.sectionsGrading V.1) (S.sectionsUnit V.1 a)) =
      U.ι.appLE U (q ⁻¹ᵁ ⊤) (by rw [Scheme.Hom.preimage_top,Scheme.Opens.ι_preimage_self])
        (T.hom.app V.1 a) := by
    rw [← structureSection_eq S V]
    exact affineIso_hom_app_structureSection S V a
  let b := T.hom.app V.1 a
  have hq : q.stalkMap y ((Proj (S.sectionsGrading V.1)).presheaf.germ ⊤ p trivial
          (Proj.zeroToGlobal (S.sectionsGrading V.1) (S.sectionsUnit V.1 a))) =
      t (T.left.presheaf.germ U (j z) hz b) := by
    rw [q.germ_stalkMap_apply ⊤ y trivial,eq]
    dsimp only [t, b, Scheme.Hom.appLE, CommRingCat.comp_apply]
    erw [U.ι.germ_stalkMap_apply U y hz, U.toScheme.presheaf.germ_res_apply]
    rfl
  refine (ha (S.sectionsUnit V.1 a)).trans (congrArg ρ ?_)
  change (inv t ≫ j.stalkMap z) (q.stalkMap y _) = _
  rw [hq,CommRingCat.comp_apply,IsIso.hom_inv_id_apply]
  exact j.germ_stalkMap_apply U z hz b

end
end RationalCurves.EveryPoint
