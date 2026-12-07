import FanoThreefolds.QuadricsResidualFixedPart
import FanoThreefolds.QuadricsRegularCurve
import FanoThreefolds.IntrinsicRecognition
import FanoThreefolds.RecognitionEmbedding
import FanoThreefolds.QuadricsEquations
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import FanoThreefolds.QuadricsImageIdentification

section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite

universe u
namespace FanoThreefolds

attribute [local instance] recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance quadricsSeparationMonoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 4)

include hd ample sq cube in
/-- Every integral surface in X sees a nonzero global section of H. -/
theorem quadricsNoFixedDivisor (P : X.IdealSheafData) (prime : IsIntegral P.subscheme)
    (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral P.subscheme := prime
  have reg := isRegular_of_smooth_over_field s
  have rank := indexTwoSectionCount s hd H ample sq
  rw [cube] at rank
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (w : Γ(H, ⊤))
  obtain ⟨B,eff,M,inv,e,bij,product,moves⟩ := exists_fixedResidualSystem reg H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hw)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free := fixedResidual_detects_surfaces s hd M moves
  have empty := quadrics_fixedPart_eq_top s hd H ample sq cube B M e f bij product free
  obtain ⟨a, ha⟩ := free P prime dim
  have avoids := fixedPrime_nonvanishing P M a ha
  let y := P.subschemeι (genericPoint P.subscheme)
  have na : a ≠ 0 := by
    intro eq
    rw [Stacks.NonvanishingSpelling.mem_nonvanishingOpen_iff, eq, map_zero] at avoids
    exact avoids (Submodule.zero_mem _)
  refine ⟨f.app ⊤ a, fixedRestriction_ne_zero_of_generic P H _ ?_⟩
  apply (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme H _ y).2
  change y ∉ (zeroScheme X H (f.app ⊤ a)).support
  rw [product a na, empty, Scheme.IdealSheafData.top_mul]
  exact (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme M a y).1 avoids

include hd ample sq cube in
/-- Every regular pair of fundamental members cuts a genus-one curve whose
polarization separates length two. The intermediate members may be singular. -/
theorem quadricsRegularPair_separates (t : H.sections)
    (reg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let G := (Scheme.Modules.pullback D.subschemeι).obj H
    letI := isInvertible_pullbackObj D.subschemeι H
    ∀ z : G.sections, IsRegularSection D.subscheme.sheaf.obj D.subscheme.ringCatSheaf.2 z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      SurjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) ((Scheme.Modules.pullback C.subschemeι).obj G) := by
  intro D G z rz C
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  let q := C.subschemeι ≫ D.subschemeι ≫ s
  let N := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι G
  have ampleG := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion D.subschemeι H ample
  have ampleN := Scheme.Modules.isAmple_modulePullback_of_isClosedImmersion C.subschemeι G ampleG
  obtain ⟨d,constants,g,degree⟩ := quadricsRegularSectionCurve s hd H ample sq t reg z rz
  rw [cube] at degree
  change invertibleCurveDegree k q d.le N = 4 at degree
  exact genusOne_separates_of_three_le_degree q d constants g
    (regularPairDualizingTrivial s hd H sq t reg z rz) N ampleN
    ((by decide : (3 : ℤ) ≤ 4).trans_eq degree.symm)

include hd ample sq cube in
/-- The actual complete system generates every stalk of the polarization. -/
theorem quadricsGlobalGeneration : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank := indexTwoSectionCount s hd H ample sq
  rw [cube] at rank
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ha)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  obtain ⟨b, _, rz⟩ := fixedCartier_regularSection s hd H ⟨a,ha⟩
    (quadricsNoFixedDivisor s hd H ample sq cube) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let N := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι G
  have sep := quadricsRegularPair_separates s hd H ample sq cube t reg z rz
  have both := (quadricsRegularPairRestriction s hd H ample sq t reg z rz).1
  have first := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample sq 1 (by decide))).1
  exact recognitionGenerates_of_member H _ first
    (recognitionGenerates_of_member G _ both.of_comp
      (generatesStalks_id_of_surjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) N sep))

include hd ample sq cube in
/-- All degree-two test schemes, including tangent directions, are separated
on the original polarized threefold. -/
theorem quadricsSeparation : SurjectsOnDegreeTwo s H := by
  intro Z r hr degree
  letI := hr
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  by_contra fail
  let f := recognitionRestriction s H r
  let V := LinearMap.ker f
  let G₀ := (Scheme.Modules.pullback r).obj H
  letI : Stacks.Ample.IsInvertibleModule Z G₀ := isInvertible_pullbackObj r H
  have source := indexTwoSectionCount s hd H ample sq
  rw [cube] at source
  have target := recognitionPairSectionRank (r ≫ s) G₀ degree
  letI : Module.Finite k (globalSectionsOverField k s H) := Module.finite_of_finrank_pos (R := k) (by omega)
  letI : Module.Finite k (globalSectionsOverField k (r ≫ s) G₀) :=
    Module.finite_of_finrank_pos (R := k) (by omega)
  have total := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  have targetRank : Module.finrank k (globalSectionsOverField k (r ≫ s)
      ((Scheme.Modules.pullback r).obj H)) = 2 := target
  have upper : Module.finrank k (LinearMap.range f) ≤ 2 := bound.trans_eq targetRank
  have large : 0 < Module.finrank k V := by change 0 < Module.finrank k (LinearMap.ker f); omega
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos large
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have an : a.1 ≠ 0 := fun eq => ha (Subtype.ext eq)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a.1 : Γ(H, ⊤))
  have ht : t.eval (op ⊤) = a.1 := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne an)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have gen := quadricsGlobalGeneration s hd H ample sq cube
  obtain ⟨b,hb,rz⟩ := fixedSubsystem_regularSection s hd H V
    (fun P prime dim => @fixedTest_kernelMoves k _ X Z s _ r hr degree H _ ample gen fail P prime dim) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  have sep := quadricsRegularPair_separates s hd H ample sq cube t reg z rz
  have both := (quadricsRegularPairRestriction s hd H ample sq t reg z rz).1
  have first := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample sq 1 (by decide))).1
  exact fail (fixedTestFactor_of_pair s H r degree (t.eval (op ⊤)) b (by rw [ht]; exact a.2) hb z
    (Stacks.SheafOfModules.sectionsOfTop_eval_top G _) sep first both.of_comp)

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.ProjectiveSpace.Cohomology
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds

private theorem restriction_surjective_of_composite {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (sur : Function.Surjective (pullbackGlobalSections (f ≫ g) L)) :
    Function.Surjective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  intro x
  obtain ⟨z, hz⟩ := sur (e.hom.app ⊤ x)
  refine ⟨pullbackGlobalSections g L z, Scheme.Modules.hom_app_injective e (op ⊤) ?_⟩
  exact (ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g L) z).trans hz

private theorem restriction_surjective_of_module_iso {X Y : Scheme.{u}}
    (f : X ⟶ Y) {L L' : Y.Modules} (e : L ≅ L') (sur : Function.Surjective (pullbackGlobalSections f L)) :
    Function.Surjective (pullbackGlobalSections f L') := by
  let p := (Scheme.Modules.pullback f).mapIso e
  intro x
  obtain ⟨y, hy⟩ := sur (p.inv.app ⊤ x)
  exact ⟨e.hom.app ⊤ y, (pullbackGlobalSections_natural f e.hom y).trans
    ((congrArg (p.hom.app ⊤) hy).trans (Scheme.Modules.app_inv_app p.symm ⊤ x))⟩

/-- A basis of six sections which separates the length-two subschemes gives a
closed immersion into the polynomial projective five-space. The pullback map
on all linear forms is bijective over the original coefficient field. -/
theorem quadricsEmbedding_of_degreeTwo {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (count : Module.finrank k (globalSectionsOverField k s H) = 6)
    (sep : SurjectsOnDegreeTwo s H) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 5), IsClosedImmersion j ∧
      j ≫ projToSpecCoeff k 5 = s ∧ Nonempty (quadricsTwist j 1 ≅ H) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k 5) 1)) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s H
  have rank : Module.finrank k Γ(H, ⊤) = 6 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(H, ⊤) rank
  have spans (x : Γ(H, ⊤)) : x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 6) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have generated : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin 6 => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s H _ spans (generatesStalks_id_of_surjectsOnDegreeTwo s H sep)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i : Fin 6 => b i) generated s
  let M := projectiveSpaceTwistingSheaf 5 S
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 5 S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ generated s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun i : Fin 6 => b i) generated s
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom 5 S) := projectiveSpaceOver_isProper 5 S
  let T := fun i : ULift.{u} (Fin 6) => projectiveSpaceCoordSection 5 S i.down
  have pin (i : ULift.{u} (Fin 6)) : e.hom.app ⊤ (pullbackSectionTop φ M (T i)) = b i.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he i.down
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span s
    (Stacks.Tag01VT.projectiveSpaceHom 5 S) φ hφ M H e T _ pin spans sep
  have surφ : Function.Surjective (pullbackGlobalSections φ M) := by
    intro x
    obtain ⟨z,hz⟩ := exists_eq_pullbackSectionTop_of_span s _ φ hφ M e T _ pin spans (e.hom.app ⊤ x)
    exact ⟨z, (pullbackGlobalSections_eq_pullbackSectionTop φ M z).trans
      (Scheme.Modules.hom_app_injective e (op ⊤) hz)⟩
  let m := (polynomialComparison k 5).iso
  let j := φ ≫ m.hom
  let p := projToSpecCoeff k 5
  let L : (AlgebraicGeometry.Proj (polyGrading k 5)).Modules := twistingSheaf (polyGrading k 5) (1 : ℤ)
  let cmp : (Scheme.Modules.pullback m.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k 5)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k 5 1
  have fac : j ≫ m.inv = φ := by simp [j]
  have tri : j ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k 5)).trans hφ)
  let pol : (Scheme.Modules.pullback j).obj L ≅ H :=
    (Scheme.Modules.pullback j).mapIso cmp.symm ≪≫
      (Scheme.Modules.pullbackComp j m.inv).app _ ≪≫ (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e
  refine ⟨j, inferInstanceAs (IsClosedImmersion (φ ≫ m.hom)), tri, ⟨pol⟩, ?_⟩
  let r := recognitionRestriction p L j
  have sur : Function.Surjective r := by
    have h := restriction_surjective_of_module_iso j cmp
      (restriction_surjective_of_composite j m.inv M (fac.symm ▸ surφ))
    intro y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop j L x).symm.trans hx⟩
  have sourceRank : Module.finrank k (globalSectionsOverField k p L) = 6 := by
    refine (finrank_globalSectionsOverField k p L).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k 5 L 0).toLinearEquiv.finrank_eq.trans ?_)
    change Module.finrank k (twistCohomology k 5 1 0) = 6
    rw [(twistCohomologyIsoHomogeneous k 5 1 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    decide
  have targetRank : Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) = 6 := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans
      ((finrank_cohomologyOverField_eq_of_iso k s pol 0).trans ((finrank_globalSectionsOverField k s H).symm.trans count))
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k p L) (by omega)
  letI := Module.finite_of_finrank_pos (R := k)
    (M := globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) (by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r)
    (sourceRank.trans targetRank.symm)).mpr sur, sur⟩

end FanoThreefolds

end

section

open AlgebraicGeometry CategoryTheory

universe u

namespace FanoThreefolds

/-- The complete hyperplane system of an intrinsic polarized index-two
threefold of degree four embeds it as a scheme-theoretic intersection of two
quadrics in polynomial projective five-space over the coefficient field. -/
theorem intrinsicTwoQuadricsRecognitionStatement_proved : IntrinsicTwoQuadricsRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ hd H _ ample square degree
  have count := indexTwoSectionCount s hd H ample square
  have six : Module.finrank k (globalSectionsOverField k s H) = 6 := by
    rw [degree] at count
    omega
  obtain ⟨j, closed, triangle, ⟨e⟩, complete⟩ := quadricsEmbedding_of_degreeTwo s H six
    (quadricsSeparation s hd H ample square degree)
  letI := closed
  obtain ⟨v, _, regular, ideal⟩ := degreeFour_image_ideal_of_polarized_closedImmersion
    s hd H ample square degree j triangle e complete
  exact ⟨six, ⟨5, j, closed, triangle, ⟨e⟩⟩, ⟨j, closed, triangle, ⟨e⟩, complete, v 0, v 1, regular, ideal⟩⟩

end FanoThreefolds

end
