import RationalCurves.ConeSection
import RationalCurves.ConeInverse
import MiyaokaMori.Paper.S2WeightedJets.Cone.PuncturedConeIsPuncturedLineBundleBackwardForward
import MiyaokaMori.Paper.S2WeightedJets.Cone.PuncturedConeIsPuncturedLineBundleForward
import MiyaokaMori.Paper.S2WeightedJets.Cone.PuncturedConeIsPuncturedLineBundleForwardBackward
import MiyaokaMori.AlgebraicGeometry.Modules.TotalSpace.TotalSpaceSmoothRelativeDimension
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.RankAtStalkOfIsLineBundle

/-! Version 13, lines 181–192. The line torsor over X × X and its
smooth relative dimension over the first copy of X. -/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Limits
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

abbrev torsorLine (e : ProjectiveEmbedding K X N) :=
  conePuncturedLineBundle e (M e)

theorem torsor_formula (e : ProjectiveEmbedding K X N) : torsorLine e =
    Scheme.Modules.tensor
      ((Scheme.Modules.pullback (pullback.fst (overField K X) (overField K X))).obj (M e))
      ((Scheme.Modules.pullback (pullback.snd (overField K X) (overField K X))).obj
        (Scheme.Modules.moduleSheafDual (e.oX 1))) := rfl

theorem torsor :
    ∃ a : punctured E ≅ (Scheme.totalSpacePunctured (torsorLine e)).toScheme,
      a.hom ≫ (Scheme.totalSpacePunctured (torsorLine e)).ι ≫
        (Scheme.totalSpace (torsorLine e)).hom = τ E :=
  by
    obtain ⟨α,hα⟩ := puncturedCone_exists_isConeToTotalSpaceHom e E (M e) E.deg_pos
    obtain ⟨β,hβ⟩ := ConeInverse.puncturedTotalSpace_exists_isTotalSpaceToConeHom e E (M e) E.deg_pos
    exact ⟨⟨α,β,
      isConeToTotalSpaceHom_comp_isTotalSpaceToConeHom e E (M e) E.deg_pos α β hα hβ,
      isTotalSpaceToConeHom_comp_isConeToTotalSpaceHom e E (M e) E.deg_pos α β hα hβ⟩,hα.1⟩

theorem projection_smooth : SmoothOfRelativeDimension 1 (τ E) := by
  obtain ⟨a,ha⟩ := torsor E
  rw [← ha]
  have : SmoothOfRelativeDimension 1 (Scheme.totalSpace (torsorLine e)).hom :=
    Scheme.totalSpace_smoothOfRelativeDimension _ 1
      (fun x => Scheme.Modules.rankAtStalk_eq_one_of_isLineBundle _ x)
  rw [show 1 = 0+(0+1) by decide]
  exact inferInstanceAs (SmoothOfRelativeDimension (0+(0+1))
    (a.hom ≫ (Scheme.totalSpacePunctured (torsorLine e)).ι ≫
      (Scheme.totalSpace (torsorLine e)).hom))

theorem relative_smooth (n : ℕ) [SmoothOfRelativeDimension n (overField K X)] :
    SmoothOfRelativeDimension (n+1) (π₁ E) := by
  have := projection_smooth E
  have hbc : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension n) :=
    smoothOfRelativeDimension_isStableUnderBaseChange n
  have : SmoothOfRelativeDimension n (pullback.fst (overField K X) (overField K X)) :=
    hbc.of_isPullback (IsPullback.of_hasPullback _ _).flip inferInstance
  rw [show n+1 = 1+n by omega]
  unfold π₁
  infer_instance

end
end RationalCurves.Cone
