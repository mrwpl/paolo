import RationalCurves.CoordinateSections

/-! The weighted polynomial charts are compatible with both restriction
and the scalar substitutions used in the jet equations. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

open Scheme.weightedSymAlgebra MvPolynomial Jets
variable {U A V : C.Opens} {L} {x : Γ(L,U)} {y : Γ(L,V)}
  (h : IsFrame L U x) (a : A ≤ U) (ha : IsAffineOpen A)

theorem polynomial_res {B : C.Opens} (hb : IsAffineOpen B) (t : B ≤ A)
    (u : (algebra L k r).sectionsRing A) :
    localPoly k r h (t.trans a) hb ((algebra L k r).sectionsRestrictHom t u) =
      MvPolynomial.map (restriction t) (localPoly k r h a ha u) := by
  let f := localPoly k r h a ha
  have ee : (localPoly k r h (t.trans a) hb).toRingHom.comp
      (((algebra L k r).sectionsRestrictHom t).comp f.symm.toRingHom) = MvPolynomial.map (restriction t) := by
    apply MvPolynomial.ringHom_ext
    · intro t'
      simp only [f,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,polynomial_symm_C,
        Scheme.GradedQCAlgebra.sectionsUnitHom_naturality,local_scalar,map_C] <;> rfl
    · rintro ⟨q,j⟩
      simp only [f,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,polynomial_symm_X,
        variableSection_res,local_generator,map_X]
  have e := DFunLike.congr_fun ee (f u)
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply] at e
  exact e

theorem polynomial_change (g : IsFrame L V y) (b : A ≤ V) (z : Γ(C,A))
    (e : L.res a x = z • L.res b y) (u : (algebra L k r).sectionsRing A) :
    localPoly k r h a ha u = rescale z (localPoly k r g b ha u) := by
  let f := localPoly k r g b ha
  have ee : (localPoly k r h a ha).toRingHom.comp f.symm.toRingHom =
      (rescale z).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro t'
      simp only [f,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,polynomial_symm_C,local_scalar,
        AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rescale_C]
    · rintro ⟨q,j⟩
      simp only [f,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,polynomial_symm_X,
        variableSection_change k r h a g b z e,map_mul,local_scalar,local_generator,
        AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,rescale_X]
  have H := DFunLike.congr_fun ee (f u)
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,RingEquiv.symm_apply_apply] at H
  exact H

end
end RationalCurves.Ambient
