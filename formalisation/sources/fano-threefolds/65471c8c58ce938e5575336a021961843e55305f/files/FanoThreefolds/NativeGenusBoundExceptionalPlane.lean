import MMP.AlgebraicGeometry.Resolution.Blowup.SmoothFibreTwist
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankPullbackFree

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}

private theorem free_at_rational_point (C : Z.Modules) (r : ℕ)
    (h : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} C r)
    (j : Spec (.of K) ⟶ Z) :
    Nonempty (SheafOfModules.free (R := (Spec (.of K)).ringCatSheaf) (ULift.{u} (Fin r)) ≅
      (Scheme.Modules.pullback j).obj C) := by
  obtain ⟨q,hq,card⟩ := h.exists_isFiniteLocallyFreeOfRankData
  have top : iSup q.X = ⊤ := (Opens.coversTop_iff Z q.X).1 q.coversTop
  let z := genericPoint (Spec (.of K))
  have hz : j z ∈ iSup q.X := by rw [top]; trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hz
  have hj : Set.range j ⊆ q.X i := by
    rintro _ ⟨u,rfl⟩
    rw [Subsingleton.elim u z]
    exact hi
  letI : IsIso (q.generators i).π := hq.isIso i
  let e := Scheme.Modules.restrictIsoFreeOfOverIso C (q.X i) (q.generators i).I
    (asIso (q.generators i).π)
  obtain ⟨t⟩ := Stacks.ProjectiveBundleFibre.nonempty_iso_pullback_of_restrict_free C _ _ e j hj
  obtain ⟨d⟩ := card i
  let σ : ULift.{u} (Fin r) ≃ (q.generators i).I := Equiv.ulift.trans d.symm
  exact ⟨(SheafOfModules.freeFunctor).mapIso (Equiv.toIso σ) ≪≫ t⟩

open Stacks.RelativeProj Stacks.AlgebraicGeometry
open MMP.Threefold.Resolution (projectiveBundleBaseChangeTwistOneIso bundlePresentationIsoTwistOneIso)

set_option maxHeartbeats 750000 in
/-- When the centre itself is the given field point, the entire exceptional
divisor is the projective space of the conormal bundle over that same field.
The restriction of the exceptional ideal is its positive twist. -/
theorem exceptional_space (sY : Y ⟶ Spec (.of K)) (n : ℕ)
    [Smooth sY] [SmoothOfRelativeDimension (n+1) sY]
    (I : Y.IdealSheafData) (j : Spec (.of K) ⟶ I.subscheme) [IsIso j]
    (hj : j ≫ I.subschemeι ≫ sY = 𝟙 _) :
    ∃ e : AlgebraicGeometry.Proj (polyGrading K n) ≅ (exceptionalIdeal I).subscheme,
      e.hom ≫ (exceptionalIdeal I).subschemeι ≫ blowUpToBase I =
        projToSpecCoeff K n ≫ j ≫ I.subschemeι ∧
      Nonempty ((Scheme.Modules.pullback (e.hom ≫ (exceptionalIdeal I).subschemeι)).obj
        (exceptionalIdealModule I) ≅ twistingSheaf (polyGrading K n) 1) := by
  letI : IsIso (j ≫ I.subschemeι ≫ sY) := by rw [hj]; infer_instance
  letI : IsIso (I.subschemeι ≫ sY) := IsIso.of_isIso_comp_left j _
  letI : SmoothOfRelativeDimension 0 (I.subschemeι ≫ sY) := inferInstance
  letI : Smooth (I.subschemeι ≫ sY) := SmoothOfRelativeDimension.smooth 0 _
  let C := Stacks.Conormal.conormalSheafDegreeOne I.subschemeι
  letI rank : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} C (n+1) :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u}
      (Stacks.Conormal.conormalDegreeOneIso I.subschemeι)
      (Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension
        I.subschemeι sY (n+1) 0)
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} C :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree C (n+1)
  let p := exceptionalSubschemeMap I
  obtain ⟨hF⟩ := free_at_rational_point C (n+1) rank j
  have : (SheafOfModules.free (R := (Spec (CommRingCat.of K)).ringCatSheaf)
      (ULift.{u} (Fin (n + 1)))).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineQcohEquivalence.isQuasicoherent_free _
  obtain ⟨θ, hθ, ⟨β⟩⟩ := Stacks.ProjectiveBundleFibre.exists_iso_freeProjectiveBundle K n
  let Ff := SheafOfModules.free (R := (Spec (CommRingCat.of K)).ringCatSheaf)
    (ULift.{u} (Fin (n + 1)))
  let B := bundlePresentationIso Ff
  let ψ := θ ≪≫ B
  let bc := projectiveBundleBaseChange j C Ff hF
  have hψ : ψ.hom ≫ projectiveBundleToBase _ Ff = projToSpecCoeff K n :=
    (Category.assoc _ _ _).trans ((congrArg (fun k => θ.hom ≫ k)
      (bundlePresentationIso_hom_comp_toBase Ff)).trans hθ)
  have hP : IsPullback (ψ.hom ≫ bc) (projToSpecCoeff K n) (projectiveBundleToBase _ C) j := by
    refine (isPullback_projectiveBundleToBase_baseChange j C Ff hF).flip.of_iso
      ψ.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · simp [bc]
    · simp [← hψ]
  let δ := exceptionalDivisorIsoProjectiveBundle sY I
  have h' : IsPullback ((ψ.hom ≫ bc) ≫ δ.inv) (projToSpecCoeff K n) p j :=
    hP.of_iso (Iso.refl _) δ.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (δ.eq_inv_comp.mpr (exceptionalDivisorIsoProjectiveBundle_hom_toCentre sY I)) (by simp)
  let t := (ψ.hom ≫ bc) ≫ δ.inv
  letI : IsIso t := h'.isIso_fst_of_isIso inferInstance
  have w : t ≫ p = projToSpecCoeff K n ≫ j := h'.w
  refine ⟨asIso t,?_,⟨?_⟩⟩
  · have face : p ≫ I.subschemeι = (exceptionalIdeal I).subschemeι ≫ blowUpToBase I :=
      Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
    change t ≫ (exceptionalIdeal I).subschemeι ≫ blowUpToBase I = _
    rw [← face,← Category.assoc,w,Category.assoc]
  · have hcomp : t ≫ δ.hom = θ.hom ≫ B.hom ≫ bc := by simp [t,ψ]
    exact ((Scheme.Modules.pullbackComp t _).app _).symm ≪≫
      (Scheme.Modules.pullback t).mapIso (exceptionalTwistOneIso sY I).symm ≪≫
      (Scheme.Modules.pullbackComp _ _).app _ ≪≫
      (Scheme.Modules.pullbackCongr hcomp).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
      (Scheme.Modules.pullback θ.hom).mapIso
        (((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
          (Scheme.Modules.pullback B.hom).mapIso
            (projectiveBundleBaseChangeTwistOneIso j C Ff hF) ≪≫
          bundlePresentationIsoTwistOneIso Ff) ≪≫ β

/-- The centre can be specified simply by the section of the structure map. -/
theorem exceptional_plane (s : Y ⟶ Spec (.of K)) [Smooth s] [SmoothOfRelativeDimension 3 s]
    (p : Spec (.of K) ⟶ Y) [IsClosedImmersion p] (hp : p ≫ s = 𝟙 _) :
    ∃ e : AlgebraicGeometry.Proj (polyGrading K 2) ≅ (exceptionalIdeal p.ker).subscheme,
      e.hom ≫ (exceptionalIdeal p.ker).subschemeι ≫ blowUpToBase p.ker =
        projToSpecCoeff K 2 ≫ p ∧
      Nonempty ((Scheme.Modules.pullback (e.hom ≫ (exceptionalIdeal p.ker).subschemeι)).obj
        (exceptionalIdealModule p.ker) ≅ twistingSheaf (polyGrading K 2) 1) := by
  have h : p.toImage ≫ p.ker.subschemeι = p := p.toImage_imageι
  obtain ⟨e,w,L⟩ := exceptional_space s 2 p.ker p.toImage
    (by rw [← Category.assoc,h,hp])
  exact ⟨e,w.trans (congrArg (fun g => projToSpecCoeff K 2 ≫ g) h),L⟩

end FanoThreefolds.PanelE.GenusBound.Point
