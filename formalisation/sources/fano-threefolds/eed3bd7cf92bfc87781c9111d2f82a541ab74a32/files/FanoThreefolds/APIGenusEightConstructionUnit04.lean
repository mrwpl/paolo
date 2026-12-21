import FanoThreefolds.APIGenusEightConstructionUnit03
import FanoThreefolds.APIGenusEightConstructionUnit47

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelE.API20261208.GenusEight.Frame
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

noncomputable def smallOver (S : Scheme.{u}) : Grassmannian.schemeOver 4 6 S ⟶ projectiveSpaceOver 14 S :=
  pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} 4 6))
    (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} 14))
    (𝟙 S) fourteen (𝟙 _) (by simp) (by simp)

instance (S : Scheme.{u}) : IsClosedImmersion (smallOver S) := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    ⟨fun a c ha hc => @IsClosedImmersion.comp _ _ _ a c ha hc⟩
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance
    (inferInstanceAs (IsClosedImmersion fourteen)) (Category.id_comp _).symm (by simp)

theorem smallOver_fst (S : Scheme.{u}) : smallOver S ≫ (projectiveSpaceOver.over 14 S).hom =
    (Grassmannian.schemeOver.over 4 6 S).hom := (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem smallOver_snd (S : Scheme.{u}) : smallOver S ≫ projectiveSpaceOver.toIntegralAtUniverse 14 S =
    Grassmannian.schemeOver.toIntegral 4 6 S ≫ fourteen := pullback.lift_snd _ _ _

noncomputable def immersion (k : Type u) [Field k] :
    Grassmannian.schemeOverRing 4 6 (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k 14) :=
  smallOver (Spec (.of k)) ≫ (polynomialComparison k 14).iso.hom

instance (k : Type u) [Field k] : IsClosedImmersion (immersion k) :=
  inferInstanceAs (IsClosedImmersion (smallOver _ ≫ (polynomialComparison k 14).iso.hom))

theorem immersion_over (k : Type u) [Field k] : immersion k ≫ projToSpecCoeff k 14 =
    (Grassmannian.schemeOver.over 4 6 (Spec (.of k))).hom := by
  exact (Category.assoc (smallOver _) (polynomialComparison k 14).iso.hom _).trans
    ((congrArg (smallOver _ ≫ ·) (polynomialComparison k 14).toBase).trans (smallOver_fst _))

theorem signed_twist (n : ℤ) : Nonempty ((Scheme.Modules.pullback (signedEmbedding (ULift.{u} ℤ))).obj
    (projectiveSpaceAtUniverseTwistingSheaf large n) ≅ projectiveSpaceAtUniverseTwistingSheaf 14 n) :=
  Stacks.ProjectiveSpace.nonempty_pullbackTwist_projMap _ _ (compression _)
    (Proj.irrelevant_le_map_of_surjective _ (compression_surjective _)) (compression_surjective _)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (large + 1)) (ULift.{u} ℤ)) n

noncomputable abbrev nativeTwist (k : Type u) [Field k] (n : ℤ) :=
  (Scheme.Modules.pullback (Grassmannian.schemeOver.toIntegral 4 6 (Spec (.of k)) ≫ Grassmannian.pluckerMap 4 6)).obj
    (projectiveSpaceAtUniverseTwistingSheaf large n)

noncomputable def immersionTwistIso (k : Type u) [Field k] (n : ℤ) : nativeTwist k n ≅ sectionTwist (immersion k) n := by
  let S := Spec (.of k)
  let γ := smallOver S
  let π := projectiveSpaceOver.toIntegralAtUniverse 14 S
  let s := Grassmannian.schemeOver.toIntegral 4 6 S
  let m := (polynomialComparison k 14).iso
  let W := projectiveSpaceAtUniverseTwistingSheaf large n
  let L := projectiveSpaceAtUniverseTwistingSheaf 14 n
  have native : s ≫ Grassmannian.pluckerMap 4 6 = (γ ≫ π) ≫ signedEmbedding (ULift.{u} ℤ) :=
    (congrArg (s ≫ ·) fourteen_signed.{u}.symm).trans ((Category.assoc s fourteen _).symm.trans
      (congrArg (· ≫ signedEmbedding (ULift.{u} ℤ)) (smallOver_snd S).symm))
  have comp : immersion k ≫ m.inv = γ := by simp [immersion, m, γ, S]
  let cmp : (Scheme.Modules.pullback m.inv).obj ((Scheme.Modules.pullback π).obj L) ≅ twistingSheaf (polyGrading k 14) n :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 14)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 14 n
  exact (Scheme.Modules.pullbackCongr native).app W ≪≫
    ((Scheme.Modules.pullbackComp (γ ≫ π) (signedEmbedding (ULift.{u} ℤ))).app W).symm ≪≫
    (Scheme.Modules.pullback (γ ≫ π)).mapIso (signed_twist.{u} n).some ≪≫ ((Scheme.Modules.pullbackComp γ π).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr comp.symm).app _ ≪≫ ((Scheme.Modules.pullbackComp (immersion k) m.inv).app _).symm ≪≫
    (Scheme.Modules.pullback (immersion k)).mapIso cmp

end FanoThreefolds.PanelE.API20261208.GenusEight.Frame
