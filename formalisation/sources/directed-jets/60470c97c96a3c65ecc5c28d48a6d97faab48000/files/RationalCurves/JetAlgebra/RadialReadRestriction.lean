import RationalCurves.JetAlgebra.AffineReadNaturality

/-! Restriction naturality of the actual universal radial affine reader. -/

open CategoryTheory AlgebraicGeometry RationalCurves.AffinePoint RationalCurves.Jets
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V W : C.toScheme.affineOpens) (h : W.1 ≤ V.1) (k b : ℕ)

theorem fullRadialGeometryRead_restrict :
    (radialRestrictionRing C V W h k b).comp
      (basedJetGeometryRead (fullTwistedCone X C f) V k
        (fullGeometricRadialJet X C f V k b) (fullGeometricRadialJet_over X C f V k b)) =
      (basedJetGeometryRead (fullTwistedCone X C f) W k
        (fullGeometricRadialJet X C f W k b) (fullGeometricRadialJet_over X C f W k b)).comp
        ((fullTwistedCone X C f).left.presheaf.map (homOfLE
          ((TopologicalSpace.Opens.map (fullTwistedCone X C f).hom.base).monotone h)).op).hom := by
  let Z := fullTwistedCone X C f
  let Zv : Z.left.affineOpens := ⟨Z.hom ⁻¹ᵁ V.1,V.2.preimage Z.hom⟩
  let Zw : Z.left.affineOpens := ⟨Z.hom ⁻¹ᵁ W.1,W.2.preimage Z.hom⟩
  let gV := fullGeometricRadialJet X C f V k b
  let gW := fullGeometricRadialJet X C f W k b
  let j : space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,W.1)) (k+1)) ⟶
      space (Trunc (MvPolynomial (Fin b) Γ(C.toScheme,V.1)) (k+1)) :=
    Spec.map (CommRingCat.ofHom (radialRestrictionRing C V W h k b))
  have hZW : Zw.1 ≤ Zv.1 := (TopologicalSpace.Opens.map Z.hom.base).monotone h
  have hgV := basedJetGeometry_lands Z V k gV (fullGeometricRadialJet_over X C f V k b)
  have hgW := basedJetGeometry_lands Z W k gW (fullGeometricRadialJet_over X C f W k b)
  have hjV : ⊤ ≤ (j ≫ gV) ⁻¹ᵁ Zv.1 := by
    rw [Scheme.Hom.comp_preimage]
    intro x _
    exact hgV (show j x ∈ ⊤ from trivial)
  have hgWV : ⊤ ≤ gW ⁻¹ᵁ Zv.1 :=
    hgW.trans ((TopologicalSpace.Opens.map gW.base).monotone hZW)
  have ec := affineRead_change_ring Zv gV hgV (radialRestrictionRing C V W h k b) hjV
  have em := affineRead_congr Zv (fullGeometricRadialJet_restrict X C f V W h k b) hjV hgWV
  have er := affineRead_restrict Zv Zw hZW gW hgW hgWV
  exact ec.symm.trans (em.trans er)

end
end RationalCurves.JetAlgebra
