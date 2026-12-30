import RationalCurves.SeparatePullback
import RationalCurves.RelativeProjection
import MiyaokaMori.AlgebraicGeometry.Modules.Pullback.PullbackUnitOpenImmersion

/-! Compute the differential of the second projection on d of an
actual function, with source differential relative to the first. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Tangent
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S) (p : W ⟶ Limits.pullback t s)
  {V : X.Opens} {A : W.Opens}

theorem productForms_along (v : Γ(Omega s,V)) :
    (productForms t s p).hom.app ((right t s p) ⁻¹ᵁ V) (along (right t s p) _ _ v) =
      along p _ _ ((squareForms t s).hom.app (Limits.pullback.snd t s ⁻¹ᵁ V)
        (along (Limits.pullback.snd t s) _ _ v)) := by
  let b := Limits.pullback.snd t s
  let α := (Scheme.Modules.pullbackComp p b).app (Omega s)
  change ((Scheme.Modules.pullback p).map (squareForms t s).hom).app _
    (α.inv.app ((p ≫ b) ⁻¹ᵁ V) (along (p ≫ b) _ V v)) = _
  rw [show α.inv.app ((p ≫ b) ⁻¹ᵁ V) (along (p ≫ b) _ V v) =
    along p _ (b ⁻¹ᵁ V) (along b _ V v) from pullbackComp_inv_app_unit p b _ _ v]
  exact along_map (V := b ⁻¹ᵁ V) p (squareForms t s).hom (along b (Omega s) V v)

abbrev d {X S : Scheme.{u}} (s : X ⟶ S) {U : X.Opens} (r : Γ(X,U)) :=
  (Omega.universalDerivation s).d (X := op U) r

theorem squareForms_d (r : Γ(X,V)) :
    (squareForms t s).hom.app (Limits.pullback.snd t s ⁻¹ᵁ V)
      (along (Limits.pullback.snd t s) _ V (d s r)) =
        d (Limits.pullback.fst t s) (((Limits.pullback.snd t s).app V).hom r) :=
  Omega.pullbackMap_unit_app_d (Limits.pullback.snd t s) s (Limits.pullback.fst t s) t
    Limits.pullback.condition.symm V r

theorem differential_d (a : A ≤ right t s p ⁻¹ᵁ V) (r : Γ(X,V)) :
    (differential t s p).app A
      (pullbackSectionsOn (right t s p) (Omega s) V A a (d s r)) =
    d (left t s p) (((right t s p).appLE V A a).hom r) := by
  let b := Limits.pullback.snd t s
  change (Omega.baseChangeMap p (Limits.pullback.fst t s)).app A
    ((productForms t s p).hom.app A
      (((Scheme.Modules.pullback (right t s p)).obj (Omega s)).res a
        (along (right t s p) _ V (d s r)))) = _
  rw [Pfaffian.res_apply, productForms_along, squareForms_d]
  unfold right left
  rw [Scheme.Hom.comp_appLE]
  exact Omega.baseChangeMap_app_pullbackSectionsOn_d p _ (b ⁻¹ᵁ V) A a ((b.app V).hom r)

variable [Smooth s]

theorem directional (a : A ≤ right t s p ⁻¹ᵁ V) (z : Γ(fields (left t s p),A)) (r : Γ(X,V)) :
    letI := Omega_isFiniteType s
    letI := isLocallyFree_omega_of_smooth s
    evaluate (right t s p) a ((dRel t s p).app A z) (d s r) =
      dualPair z le_rfl (d (left t s p) (((right t s p).appLE V A a).hom r)) := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  change dualPair ((dRel t s p ≫ (dualPull (right t s p) (Omega s)).hom).app A z)
    le_rfl (pullbackSectionsOn (right t s p) _ V A a (d s r)) = _
  rw [dRel_comp, ← differential_d]
  rfl

end
end RationalCurves.Tangent
