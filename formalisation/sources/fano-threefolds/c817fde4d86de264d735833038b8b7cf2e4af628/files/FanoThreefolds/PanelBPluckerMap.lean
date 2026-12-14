import FanoThreefolds.PanelBPluckerFrame
import StacksFrontier.AlgebraicGeometry.RelativeProjChain.PolynomialSurjection
import StacksFrontier.AlgebraicGeometry.Limits.ProjGradedSurjection01N0
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.GradedNaturality
import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Projective
import FanoThreefolds.PanelBProposal
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.HyperplaneIsProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.TwistSectionTransport

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.SectionsToProjectiveSpace
open Stacks.AlgebraicGeometry.RelativeProjChain (polyGradedHom)
universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable abbrev large := Grassmannian.pluckerDim 3 5
abbrev Grading (R : Type u) [CommRing R] (n : ℕ) := homogeneousSubmodule (Fin (n + 1)) R

noncomputable def signedVariable (R : Type u) [CommRing R] (t : Fin (large + 1)) :
    MvPolynomial (Fin 10) R :=
  (nativeCoordEquiv.symm t).elim (fun j => X j) (fun j => -X j)

theorem signedVariable_mem (R : Type u) [CommRing R] (t : Fin (large + 1)) :
    signedVariable R t ∈ Grading R 9 1 := by
  unfold signedVariable
  cases nativeCoordEquiv.symm t with
  | inl j => exact isHomogeneous_X R j
  | inr j => exact (isHomogeneous_X R j).neg

noncomputable def compression (R : Type u) [CommRing R] : Grading R large →+*ᵍ Grading R 9 :=
  polyGradedHom (Grading R 9) (fun r => isHomogeneous_C (Fin 10) r)
    (signedVariable R) (signedVariable_mem R)

theorem compression_surjective (R : Type u) [CommRing R] : Function.Surjective (compression R) := by
  let lift : MvPolynomial (Fin 10) R →ₐ[R] MvPolynomial (Fin (large + 1)) R :=
    aeval (fun j => X (nativeCoordEquiv (Sum.inl j)))
  have retraction : (aeval (signedVariable R)).comp lift = AlgHom.id R (MvPolynomial (Fin 10) R) := by
    ext i
    simp [lift, signedVariable]
  exact fun p => ⟨lift p, AlgHom.congr_fun retraction p⟩

noncomputable def signedEmbedding (R : Type u) [CommRing R] :
    AlgebraicGeometry.Proj (Grading R 9) ⟶ AlgebraicGeometry.Proj (Grading R large) :=
  Proj.map (compression R) (Proj.irrelevant_le_map_of_surjective _ (compression_surjective R))

instance (R : Type u) [CommRing R] : IsClosedImmersion (signedEmbedding R) :=
  Proj.isClosedImmersion_map_of_surjective' _ (compression_surjective R)

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.SectionsToProjectiveSpace
open Stacks.AlgebraicGeometry.RelativeProjChain (polyGradedHom)

universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse Grassmannian.chartCover

noncomputable abbrev Chart (ι : Column) : Scheme.{u} :=
  Spec (.of (MvPolynomial (Grassmannian.ChartIndex.{u} (k := 3) (n := 5) ι) (ULift.{u} ℤ)))

noncomputable def tenSections {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) :
    Fin 10 → Γ(T, ⊤) :=
  fun i => Grassmannian.pluckerSections (k := 3) (n := 5) ι g (nativeCoordEquiv (Sum.inl i))

theorem tenSections_negative {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) (i : Fin 10) :
    Grassmannian.pluckerSections (k := 3) (n := 5) ι g (nativeCoordEquiv (Sum.inr i)) =
      -tenSections ι g i := by
  have ep : signedColumnEquiv (Sum.inl i) = plus i := rfl
  have em : signedColumnEquiv (Sum.inr i) = minus i := rfl
  simp only [tenSections, Grassmannian.pluckerSections, nativeCoordEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, ep, em]
  exact minus_minor (Grassmannian.chartMatrix (k := 3) (n := 5) ι (AffineSpace.toSpecMvPolyIntEquiv _ g)) i

theorem span_tenSections {T : Scheme.{u}} (ι : Column) (g : T ⟶ Chart ι) :
    Ideal.span (Set.range (tenSections ι g)) = ⊤ := by
  apply top_unique
  rw [← Grassmannian.span_pluckerSections (k := 3) (n := 5) ι g, Ideal.span_le]
  rintro _ ⟨t, rfl⟩
  obtain ⟨z, rfl⟩ := nativeCoordEquiv.surjective t
  cases z with
  | inl i => exact Ideal.subset_span ⟨i, rfl⟩
  | inr i =>
    rw [tenSections_negative]
    exact (Ideal.span (Set.range (tenSections ι g))).neg_mem (Ideal.subset_span ⟨i, rfl⟩)

theorem signedSections_triangle {T : Scheme.{u}}
    (s : Fin 10 → Γ(T, ⊤)) (t : Fin (large + 1) → Γ(T, ⊤))
    (hs : Ideal.span (Set.range s) = ⊤) (ht : Ideal.span (Set.range t) = ⊤)
    (hplus : ∀ i, t (nativeCoordEquiv (Sum.inl i)) = s i)
    (hminus : ∀ i, t (nativeCoordEquiv (Sum.inr i)) = -s i) :
    toProjectiveSpaceAtUniverse s hs ≫ signedEmbedding (ULift.{u} ℤ) =
      toProjectiveSpaceAtUniverse t ht := by
  let φ := compression (ULift.{u} ℤ)
  have ev : (sectionsHom s).comp φ.toRingHom = sectionsHom t := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change sectionsHom s (aeval (signedVariable _) (C c)) = sectionsHom t (C c)
      simp [sectionsHom]
    · intro l
      obtain ⟨z, rfl⟩ := nativeCoordEquiv.surjective l
      change sectionsHom s (aeval (signedVariable _) (X (nativeCoordEquiv z))) =
        sectionsHom t (X (nativeCoordEquiv z))
      cases z with
      | inl i => simp [signedVariable, hplus]
      | inr i => simp [signedVariable, hminus]
  have hirr : (HomogeneousIdeal.irrelevant (coordGrading.{u} large)).toIdeal.map
      ((sectionsHom s).comp φ.toRingHom) = ⊤ := by rw [ev]; exact map_irrelevant_eq_top t ht
  exact (Proj.fromOfGlobalSections_comp_map φ
    (Proj.irrelevant_le_map_of_surjective _ (compression_surjective _)) (sectionsHom s)
    (map_irrelevant_eq_top s hs) hirr).trans (by simp only [toProjectiveSpaceAtUniverse, ev])

noncomputable def chartNine (ι : Column) : Chart.{u} ι ⟶ projectiveSpaceAtUniverse.{u} 9 :=
  toProjectiveSpaceAtUniverse (tenSections ι (𝟙 _)) (span_tenSections ι (𝟙 _))

theorem chartNine_signed (ι : Column) :
    chartNine ι ≫ signedEmbedding (ULift.{u} ℤ) = Grassmannian.chartPluckerMap (k := 3) (n := 5) ι :=
  signedSections_triangle _ _ _ _ (fun _ => rfl) (tenSections_negative ι (𝟙 _))

noncomputable def nine : Grassmannian.scheme.{u} 3 5 ⟶ projectiveSpaceAtUniverse.{u} 9 :=
  (Grassmannian.chartCover 3 5).glueMorphisms chartNine fun ι κ => by
    let a := pullback.fst (Grassmannian.chart 3 5 ι) (Grassmannian.chart 3 5 κ)
    let b := pullback.snd (Grassmannian.chart 3 5 ι) (Grassmannian.chart 3 5 κ)
    let j := signedEmbedding (ULift.{u} ℤ)
    apply (cancel_mono j).mp
    change (a ≫ chartNine ι) ≫ j = (b ≫ chartNine κ) ≫ j
    exact (Category.assoc a (chartNine ι) j).trans
      ((congrArg (a ≫ ·) (chartNine_signed ι)).trans
        ((Grassmannian.chartPluckerMap_compat (k := 3) (n := 5) a b pullback.condition).trans
          (((congrArg (b ≫ ·) (chartNine_signed κ)).symm).trans (Category.assoc b (chartNine κ) j).symm)))

@[reassoc] theorem chart_comp_nine (ι : Column) :
    Grassmannian.chart 3 5 ι ≫ nine.{u} = chartNine ι :=
  (Grassmannian.chartCover 3 5).ι_glueMorphisms _ _ ι

theorem nine_signed : nine.{u} ≫ signedEmbedding (ULift.{u} ℤ) = Grassmannian.pluckerMap 3 5 := by
  apply (Grassmannian.chartCover 3 5).hom_ext
  change ∀ ι : Column, Grassmannian.chart 3 5 ι ≫ nine ≫ signedEmbedding (ULift.{u} ℤ) =
    Grassmannian.chart 3 5 ι ≫ Grassmannian.pluckerMap 3 5
  intro ι
  exact (Category.assoc (Grassmannian.chart 3 5 ι) nine (signedEmbedding (ULift.{u} ℤ))).symm.trans
    ((congrArg (· ≫ signedEmbedding (ULift.{u} ℤ)) (chart_comp_nine ι)).trans
      ((chartNine_signed ι).trans (Grassmannian.chart_comp_pluckerMap 3 5 ι).symm))

instance : IsClosedImmersion nine.{u} := by
  letI : IsClosedImmersion (signedEmbedding (ULift.{u} ℤ)) :=
    Proj.isClosedImmersion_map_of_surjective' _ (compression_surjective _)
  haveI : IsClosedImmersion (nine.{u} ≫ signedEmbedding (ULift.{u} ℤ)) := by
    rw [nine_signed]
    exact Grassmannian.isClosedImmersion_pluckerMap.{u} 3 5
  exact IsClosedImmersion.of_comp_isClosedImmersion nine (signedEmbedding (ULift.{u} ℤ))

end FanoThreefolds.PanelB.Plucker
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelB.Plucker
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

noncomputable def nineOver (S : Scheme.{u}) : Grassmannian.schemeOver 3 5 S ⟶ projectiveSpaceOver 9 S :=
  pullback.map (terminal.from S) (terminal.from (Grassmannian.scheme.{u} 3 5))
    (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} 9))
    (𝟙 S) nine (𝟙 _) (by simp) (by simp)

instance (S : Scheme.{u}) : IsClosedImmersion (nineOver S) := by
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    ⟨fun a c ha hc => @IsClosedImmersion.comp _ _ _ a c ha hc⟩
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance
    (inferInstanceAs (IsClosedImmersion nine)) (Category.id_comp _).symm (by simp)

theorem nineOver_fst (S : Scheme.{u}) :
    nineOver S ≫ (projectiveSpaceOver.over 9 S).hom = (Grassmannian.schemeOver.over 3 5 S).hom :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

theorem nineOver_snd (S : Scheme.{u}) :
    nineOver S ≫ projectiveSpaceOver.toIntegralAtUniverse 9 S =
      Grassmannian.schemeOver.toIntegral 3 5 S ≫ nine :=
  pullback.lift_snd _ _ _

noncomputable def immersion (k : Type u) [Field k] :
    Grassmannian.schemeOverRing 3 5 (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k 9) :=
  nineOver (Spec (.of k)) ≫ (polynomialComparison k 9).iso.hom

instance (k : Type u) [Field k] : IsClosedImmersion (immersion k) :=
  inferInstanceAs (IsClosedImmersion (nineOver _ ≫ (polynomialComparison k 9).iso.hom))

theorem immersion_over (k : Type u) [Field k] :
    immersion k ≫ projToSpecCoeff k 9 = (Grassmannian.schemeOver.over 3 5 (Spec (.of k))).hom := by
  let S := Spec (.of k)
  let m := (polynomialComparison k 9).iso.hom
  have proj : m ≫ projToSpecCoeff k 9 = (projectiveSpaceOver.over 9 S).hom :=
    (polynomialComparison k 9).toBase
  exact (Category.assoc (nineOver S) m (projToSpecCoeff k 9)).trans
    ((congrArg (nineOver S ≫ ·) proj).trans (nineOver_fst S))

theorem signed_twist (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback (signedEmbedding (ULift.{u} ℤ))).obj
      (projectiveSpaceAtUniverseTwistingSheaf large n) ≅ projectiveSpaceAtUniverseTwistingSheaf 9 n) :=
  Stacks.ProjectiveSpace.nonempty_pullbackTwist_projMap _ _ (compression _)
    (Proj.irrelevant_le_map_of_surjective _ (compression_surjective _)) (compression_surjective _)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (large + 1)) (ULift.{u} ℤ)) n

noncomputable def immersionPolarization (k : Type u) [Field k] :
    grassmannianPluckerLine k ≅ (Scheme.Modules.pullback (immersion k)).obj
      (twistingSheaf (polyGrading k 9) 1) := by
  let S := Spec (.of k)
  let γ := nineOver S
  let π := projectiveSpaceOver.toIntegralAtUniverse 9 S
  let s := Grassmannian.schemeOver.toIntegral 3 5 S
  let m := (polynomialComparison k 9).iso
  let W := projectiveSpaceAtUniverseTwistingSheaf large (1 : ℤ)
  let L := projectiveSpaceAtUniverseTwistingSheaf 9 (1 : ℤ)
  have native : s ≫ Grassmannian.pluckerMap 3 5 = (γ ≫ π) ≫ signedEmbedding (ULift.{u} ℤ) := by
    exact (congrArg (s ≫ ·) nine_signed.{u}.symm).trans
      ((Category.assoc s nine (signedEmbedding (ULift.{u} ℤ))).symm.trans
        (congrArg (· ≫ signedEmbedding (ULift.{u} ℤ)) (nineOver_snd S).symm))
  have comp : immersion k ≫ m.inv = γ := by simp [immersion, m, γ, S]
  let cmp : (Scheme.Modules.pullback m.inv).obj ((Scheme.Modules.pullback π).obj L) ≅
      twistingSheaf (polyGrading k 9) 1 :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 9)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 9 1
  exact (Scheme.Modules.pullbackCongr native).app W ≪≫
    ((Scheme.Modules.pullbackComp (γ ≫ π) (signedEmbedding (ULift.{u} ℤ))).app W).symm ≪≫
    (Scheme.Modules.pullback (γ ≫ π)).mapIso (signed_twist.{u} 1).some ≪≫
    ((Scheme.Modules.pullbackComp γ π).app L).symm ≪≫
    (Scheme.Modules.pullbackCongr comp.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp (immersion k) m.inv).app _).symm ≪≫
    (Scheme.Modules.pullback (immersion k)).mapIso cmp

end FanoThreefolds.PanelB.Plucker
end
