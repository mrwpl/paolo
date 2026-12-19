import FanoThreefolds.PanelEDoubleQuadricGeometry
import FanoThreefolds.PanelEGenusTwoSexticRecognition

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace FanoThreefolds.LowGenus
open PanelE
attribute [local instance] doubleQuadricCyclicInvertible

private theorem onChart_composite {Z Y T : Scheme.{u}} (g : Z ⟶ Y) (p : Y ⟶ T) (U : Y.Opens) :
    (g.app U).hom.comp (p.appLE ⊤ U (by simp)).hom =
      ((g ≫ p).appLE ⊤ (g ⁻¹ᵁ U) (by simp)).hom := by
  let c := p.appLE ⊤ U (by simp)
  apply congrArg (fun m : Γ(T,⊤) ⟶ Γ(Z,g ⁻¹ᵁ U) => m.hom)
  exact (congrArg (fun b => c ≫ b) (g.app_eq_appLE (U := U))).trans
    (Scheme.Hom.appLE_comp_appLE g p ⊤ U (g ⁻¹ᵁ U) (by simp) le_rfl)

/-- For a smooth quadratic cover of a smooth base, its branch scheme is smooth over the
original field. On each chart the relevant quotient is by the actual multiplication parameter. -/
theorem smoothQuadraticBranch {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [Smooth p] (N : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property N]
    (σ : (MMP.Mori.cyclicCoverSituation N).symmetricAlgebra.piece (2 : ℤ) ⟶ doubleCoverStructure Y)
    (D : Y.IdealSheafData) (eqD : MMP.Mori.zeroSchemeIdeal N 2 σ = D)
    (hs : Smooth (MMP.Mori.cyclicCoverToBase N 2 σ ≫ p)) : Smooth (D.subschemeι ≫ p) := by
  let i := D.subschemeι
  let π := MMP.Mori.cyclicCoverToBase N 2 σ
  letI : Smooth (π ≫ p) := hs
  letI : IsAffineHom π := MMP.Mori.isAffineHom_cyclicCoverToBase N 2 σ
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : LocallyOfFinitePresentation (i ≫ p) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have locally (z : D.subscheme) : ∃ V : D.subscheme.affineOpens, z ∈ V.1 ∧
      ((i ≫ p).appLE ⊤ V.1 le_top).hom.Smooth := by
    obtain ⟨U,hz,a,φ,hφ,hφC,hker,hbranch⟩ := MMP.Mori.exists_cyclicCover_chart N 2 σ (i z)
    refine ⟨⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩, hz, RingHom.smooth_def.2 ⟨?_, ?_⟩⟩
    · have ideal : D.ideal U = Ideal.span {a} := (doubleSolid_affineIdealEq eqD.symm U).trans hbranch
      have cov := (π ≫ p).smooth_appLE (isAffineOpen_top _) (U.2.preimage π) le_top
      rw [← onChart_composite i p U.1]
      apply doubleSolid_formallySmooth_branch_chart (p.appLE ⊤ U.1 le_top).hom φ (i.app U.1).hom a
        hφ (D.subschemeι_app_surjective U) hker ((D.ker_subschemeι_app U).trans ideal)
      rw [hφC, onChart_composite π p U.1]
      exact (RingHom.smooth_def.1 cov).1
    · exact (i ≫ p).finitePresentation_appLE (isAffineOpen_top _) (U.2.preimage i) le_top
  choose V mem smoothV using locally
  exact HasRingHomProperty.of_iSup_eq_top (Q := RingHom.Smooth) V
    (eq_top_iff.mpr fun z _ => Opens.mem_iSup.mpr ⟨z, mem z⟩) smoothV

theorem quarticBranchSmoothOfSuppliedCover {k : Type u} [Field k] {Q X : Scheme.{u}}
    [IsIntegral Q] (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    [Smooth (i ≫ projToSpecCoeff k 4)] (π : X ⟶ Q) [IsAffineHom π]
    (b : Γ(restrictedTwist i 4,⊤)) (hb : b ≠ 0) (alg : HasDoubleQuadricAlgebra i π b)
    (hs : Smooth (π ≫ i ≫ projToSpecCoeff k 4)) :
    Smooth ((doubleQuadricBranchIdeal i b).subschemeι ≫ i ≫ projToSpecCoeff k 4) := by
  let q := i ≫ projToSpecCoeff k 4
  let p := doubleQuadricProjection i b
  obtain ⟨e,he⟩ := doubleQuadricIso i b π alg
  letI : Smooth (π ≫ q) := hs
  have h : e.inv ≫ (π ≫ q) = p ≫ q := by rw [← he, Category.assoc, e.inv_hom_id_assoc]
  have hnative : Smooth (p ≫ q) := h ▸ inferInstanceAs (Smooth (e.inv ≫ (π ≫ q)))
  exact smoothQuadraticBranch q (restrictedTwist i (-2)) (doubleQuadricPairing i b)
    (doubleQuadricBranchIdeal i b) (doubleQuadricBranchAgreement i b hb) hnative

end FanoThreefolds.LowGenus
