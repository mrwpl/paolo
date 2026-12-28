import RationalCurves.DerivationOnChart
import RationalCurves.ConeJetFamily

/-! Evaluate Ω of X over Spec K on the actual affine chart.
Transport along Γ(Spec K) ≅ K before using the relative universal property. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Extension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {F : Type*} [Field F] [Algebra K F] {U : X.Opens}

theorem forms_on_affine (ha : IsAffineOpen U) (g : Γ(X,U) →+* F)
    (h : g.comp (Cone.fieldOn K U) = algebraMap K F) (D : Derivation K F F) :
    ∃ z : Γ(Omega (Cone.overField K X),U) →ₛₗ[g] F,
      ∀ a, z (Tangent.d (Cone.overField K X) a) = D (g a) := by
  let p := Cone.overField K X
  letI := (p.appLE ⊤ U le_top).hom.toAlgebra
  have h0 (a : Γ(Spec (CommRingCat.of K),⊤)) :
      D (g (algebraMap Γ(Spec (CommRingCat.of K),⊤) Γ(X,U) a)) = 0 := by
    let e := Scheme.ΓSpecIso (CommRingCat.of K)
    have ha' := DFunLike.congr_fun h (e.hom a)
    change g (p.appLE ⊤ U le_top (e.inv (e.hom a))) = algebraMap K F (e.hom a) at ha'
    rw [show e.inv (e.hom a) = a from ConcreteCategory.congr_hom e.hom_inv_id a] at ha'
    change D (g (p.appLE ⊤ U le_top a)) = 0
    rw [ha',D.map_algebraMap]
  obtain ⟨Z,hZ⟩ := relative_forms Γ(Spec (CommRingCat.of K),⊤) g D h0
  refine ⟨Z.comp (Omega_appIso p (isAffineOpen_top _) ha le_top).toLinearMap, fun a => ?_⟩
  change Z (Omega_appIso p (isAffineOpen_top _) ha le_top (Tangent.d p a)) = _
  rw [Omega_appIso_d]
  exact hZ _
end
end RationalCurves.Extension
