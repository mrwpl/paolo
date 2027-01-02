import RationalCurves.JetAlgebra.RadialGrading

/-! Restriction of actual weight sections under the canonical jet chart
reader. The chart-open equality is transported explicitly. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem ringPresheaf_restrict_transport {Y : Scheme.{u}}
    (F : Y.Opensᵒᵖ ⥤ CommRingCat.{u}) {U U' V V' : Y.Opens}
    (eU : U = U') (eV : V = V') (h : V ≤ U) (h' : V' ≤ U') (s : F.obj (Opposite.op U')) :
    (F.map (homOfLE h).op).hom ((F.map (eqToHom eU).op).hom s) =
      (F.map (eqToHom eV).op).hom ((F.map (homOfLE h').op).hom s) := by
  change (F.map (eqToHom eU).op ≫ F.map (homOfLE h).op).hom s =
    (F.map (homOfLE h').op ≫ F.map (eqToHom eV).op).hom s
  rw [← F.map_comp,← F.map_comp]
  congr 2

variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)
  (V W : C.toScheme.affineOpens) (h : W.1 ≤ V.1) (k : ℕ)

theorem fullJetChart_restrict
    (x : letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
      BasedJetAlgebra (relativeJetScheme.augmentation (fullTwistedCone X C f)
        (fullConeSection X C f) (fullConeSection_over X C f) V.1) k) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    ((relativeJetScheme (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k).left.presheaf.map (homOfLE
        ((TopologicalSpace.Opens.map
          (relativeJetScheme (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
            (fullConeSection_over X C f) k).hom.base).monotone h)).op).hom
      (relativeJetScheme.chartEquiv (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k (Scheme.affineSite V) x) =
      relativeJetScheme.chartEquiv (k := K) (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k (Scheme.affineSite W)
        (fullBasedJetRestrictionRing X C f V W h k x) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  let Z := fullTwistedCone X C f
  let sec := fullConeSection X C f
  let hs := fullConeSection_over X C f
  let J : Over C.toScheme := relativeJetScheme (k := K) Z sec hs k
  let hpre : J.hom ⁻¹ᵁ W.1 ≤ J.hom ⁻¹ᵁ V.1 := (TopologicalSpace.Opens.map J.hom.base).monotone h
  let ρ : Γ(J.left,J.hom ⁻¹ᵁ V.1) →+* Γ(J.left,J.hom ⁻¹ᵁ W.1) :=
    (J.left.presheaf.map (homOfLE hpre).op).hom
  let χV := relativeJetScheme.chartEquiv (k := K) Z sec hs k (Scheme.affineSite V)
  let χW := relativeJetScheme.chartEquiv (k := K) Z sec hs k (Scheme.affineSite W)
  have e : ρ.comp χV.toRingHom = χW.toRingHom.comp (fullBasedJetRestrictionRing X C f V W h k) := by
    apply basedJet_ringHom_ext (relativeJetScheme.augmentation Z sec hs V.1) k
    · intro r
      have ev := relativeJetScheme.chartEquiv_unitHom (k := K) Z sec hs k (Scheme.affineSite V) r
      have ew := relativeJetScheme.chartEquiv_unitHom (k := K) Z sec hs k (Scheme.affineSite W)
        ((C.toScheme.presheaf.map (homOfLE h).op).hom r)
      exact (congrArg ρ ev).trans
        ((ConcreteCategory.congr_hom (J.hom.naturality (homOfLE h).op) r).symm.trans
          (ew.symm.trans (congrArg χW (fullBasedJetRestrictionRing_scalar X C f V W h k r)).symm))
    · intro q a
      have ev := jetLinearPiece.chartEquiv_coeffClass Z sec hs k q V a
      have ew := jetLinearPiece.chartEquiv_coeffClass Z sec hs k q W
        ((Z.left.presheaf.map (homOfLE ((TopologicalSpace.Opens.map Z.hom.base).monotone h)).op).hom a)
      exact (congrArg ρ ev).trans
        ((jetLinearPiece.jetCoordSection_restrict Z sec hs k q h a).trans
          (ew.symm.trans (congrArg χW (fullBasedJetRestrictionRing_coeff X C f V W h k (q.val+1) a)).symm))
  exact RingHom.congr_fun e x

theorem fullJetSection_restrict (m : ℕ) (x : Γ((fullJetAlgebra X C f k).part m,V.1)) :
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
    letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
    fullBasedJetRestrictionRing X C f V W h k
      (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k V m x) =
      jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
        (fullConeSection_over X C f) k W m ((fullJetAlgebra X C f k).part m |>.res h x) := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) W.1
  let Z := fullTwistedCone X C f
  let s := fullConeSection X C f
  let hs := fullConeSection_over X C f
  let α := jetRescalingAction (k := K) Z s hs k
  let J : Over C.toScheme := relativeJetScheme (k := K) Z s hs k
  have hpre : J.hom ⁻¹ᵁ W.1 ≤ J.hom ⁻¹ᵁ V.1 := (TopologicalSpace.Opens.map J.hom.base).monotone h
  let χV := relativeJetScheme.chartEquiv (k := K) Z s hs k (Scheme.affineSite V)
  let χW := relativeJetScheme.chartEquiv (k := K) Z s hs k (Scheme.affineSite W)
  have hn := app_res' (kernel.ι (GroupSchemeAction.weightDefect α m)) h x
  change GroupSchemeAction.weightPartιApp α m W.1 ((fullJetAlgebra X C f k).part m |>.res h x) =
    (J.left.presheaf.map (homOfLE hpre).op).hom (GroupSchemeAction.weightPartιApp α m V.1 x) at hn
  apply χW.injective
  exact (fullJetChart_restrict X C f V W h k _).symm.trans
    ((congrArg (fun a : Γ(J.left,J.hom ⁻¹ᵁ V.1) => (J.left.presheaf.map (homOfLE hpre).op).hom a)
      (χV.apply_symm_apply (GroupSchemeAction.weightPartιApp α m V.1 x))).trans
      (hn.symm.trans (χW.apply_symm_apply
        (GroupSchemeAction.weightPartιApp α m W.1 ((fullJetAlgebra X C f k).part m |>.res h x))).symm))

end
end RationalCurves.JetAlgebra
