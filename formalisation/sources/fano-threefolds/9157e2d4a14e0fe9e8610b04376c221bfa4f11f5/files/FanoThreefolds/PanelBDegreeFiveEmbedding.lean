import FanoThreefolds.QuadricsNumerics
import FanoThreefolds.IntrinsicFixedDivisors
import FanoThreefolds.QuadricsRegularCurve
import FanoThreefolds.IntrinsicRecognition
import FanoThreefolds.PanelBProposal
import FanoThreefolds.PanelBPicardArithmetic
import FanoThreefolds.RecognitionEmbedding
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

universe u

namespace FanoThreefolds.PanelB

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance recognitionFixedMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [invH : Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (cube : selfIntersectionNumber k s (𝟙 X) 3 hd.le H = 5)
  (gen : Function.Surjective (zmultiplesHom X.picardGroup (X.picardClass H invH)))

include hd ample sq cube in
theorem degreeFiveSectionCount : Module.finrank k (globalSectionsOverField k s H) = 7 := by
  have n := indexTwoSectionCount s hd H ample sq
  rw [cube] at n
  omega

include hd ample sq cube gen in
/-- A nonempty fixed part and a moving residual member would give two positive
integer multiples of the hyperplane degree summing to that degree. -/
theorem degreeFive_fixedPart_eq_top (B : X.IdealSheafData) [effB : Stacks.Divisors.IsEffectiveCartierDivisor B]
    (M : X.Modules) [invM : Stacks.Ample.IsInvertibleModule X M]
    (e : M ⊗ Stacks.Divisors.divisorSheaf B ≅ H) (f : M ⟶ H)
    (onto : Function.Surjective (f.app ⊤)) : B = ⊤ := by
  classical
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : M.IsCoherent := AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible k s M
  letI := recognitionSectionsFinite s M
  let f₀ : globalSectionsOverField k s M →ₗ[k] globalSectionsOverField k s H :=
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ ⊤ (by simp)).hom).map
      ((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).map f)).hom
  have rankH := degreeFiveSectionCount s hd H ample sq cube
  have rankM : 2 ≤ Module.finrank k (globalSectionsOverField k s M) := by
    have le := LinearMap.finrank_le_finrank_of_surjective (f := f₀) onto
    omega
  letI : Nontrivial (globalSectionsOverField k s M) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : globalSectionsOverField k s M)
  let A := zeroScheme X M (a : Γ(M, ⊤))
  let t := Stacks.SheafOfModules.sectionsOfTop M (a : Γ(M, ⊤))
  have value : t.eval (op ⊤) = a := Stacks.SheafOfModules.sectionsOfTop_eval_top M _
  have regular := isRegularSection_of_eval_top_ne_zero M t (value.trans_ne ha)
  letI : Stacks.Divisors.IsEffectiveCartierDivisor A := by
    have eff := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X M t).2 regular
    rwa [value] at eff
  let line : M ≅ Stacks.Divisors.divisorSheaf A := invertibleSheafIsoZeroSchemeOfIsRegularSection M t regular ≪≫
    eqToIso (congrArg (fun z : Γ(M, ⊤) => Stacks.Divisors.divisorSheaf (zeroScheme X M z)) value)
  let h := X.picardClass H invH
  let m := X.picardClass M invM
  let b := Stacks.Divisors.picardClass B
  let p := picardIntersection k s (𝟙 X) 3 hd.le
  let φ : X.picardGroup →+ ℤ := (p.toLinearMap (fun _ => h) 0).toAddMonoidHom
  have eval (v : X.picardGroup) : φ v = p ![v,h,h] := by
    change p (Function.update (fun _ => h) 0 v) = _
    congr 1
    funext i
    fin_cases i <;> simp [Function.update]
  have five : φ h = 5 := by
    have eq : (![h,h,h] : Fin 3 → X.picardGroup) = fun _ => h := by funext i; fin_cases i <;> rfl
    rw [eval, eq]
    exact (picardIntersection_picardClass k s (𝟙 X) 3 hd.le (fun _ => H)).trans cube
  have split : b + m = h := by
    rw [add_comm]
    exact (Stacks.SheafOfModules.picardClass_schemeTensor X M (Stacks.Divisors.divisorSheaf B) invM _).symm.trans
      ((X.picardClass_eq_iff _ _ _ _).2 ⟨e⟩)
  have classA : Stacks.Divisors.picardClass A = m := (X.picardClass_eq_iff _ _ _ _).2 ⟨line.symm⟩
  have pm : 0 < φ m := by
    rw [eval, ← classA]
    exact fixedDivisor_ampleSquare_positive s hd H ample A (fixedRestrictedZero_nonempty_of_rank s M rankM a ha)
  by_contra nonempty
  have supp : (B.support : Set X).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hb =>
    nonempty ((Scheme.IdealSheafData.support_eq_bot_iff B).mp (SetLike.coe_injective hb))
  have pb : 0 < φ b := (eval b).symm ▸ fixedDivisor_ampleSquare_positive s hd H ample B supp
  obtain ⟨v,hv⟩ := gen b
  obtain ⟨w,hw⟩ := gen m
  change v • h = b at hv
  change w • h = m at hw
  exact degreeFive_excludes_positive_split φ h b m five split pb pm v w hv hw

include hd ample sq cube gen in
/-- Some global polarization section restricts nontrivially to each integral surface. -/
theorem degreeFiveNoFixedDivisor (P : X.IdealSheafData) (prime : IsIntegral P.subscheme)
    (dim : topologicalKrullDim P.subscheme = 2) :
    ∃ t : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H t ≠ 0 := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := ⟨⟩
  letI : IsIntegral P.subscheme := prime
  have rank := degreeFiveSectionCount s hd H ample sq cube
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨w,hw⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (w : Γ(H, ⊤))
  obtain ⟨B,eff,M,inv,e,bij,product,moves⟩ := exists_fixedResidualSystem (isRegular_of_smooth_over_field s) H t
    ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne hw)
  letI := eff
  letI := inv
  let f := fixedResidualMultiply M B ≫ e.hom
  have free := fixedResidual_detects_surfaces s hd M moves
  have empty := degreeFive_fixedPart_eq_top s hd H ample sq cube gen B M e f bij.2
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

end FanoThreefolds.PanelB
end

section
open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
universe u

namespace FanoThreefolds.PanelB

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

@[instance_reducible] noncomputable local instance recognitionSeparationMonoidal (X : Scheme.{u}) :
    MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
  (hd : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
  (ample : Scheme.Modules.IsAmple X H) (sq : Nonempty (sheafDual (canonicalBundle s) ≅ H ⊗ H))
  (large : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H)
  (moves : ∀ P : X.IdealSheafData, IsIntegral P.subscheme → topologicalKrullDim P.subscheme = 2 →
    ∃ a : Γ(H, ⊤), pullbackGlobalSections P.subschemeι H a ≠ 0)

include hd ample sq large in
/-- Every regular pair of fundamental members cuts a genus-one curve whose
polarization separates length two. The intermediate members may be singular. -/
theorem indexTwoRegularPair_separates (t : H.sections)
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
  change invertibleCurveDegree k q d.le N = selfIntersectionNumber k s (𝟙 X) 3 hd.le H at degree
  exact genusOne_separates_of_three_le_degree q d constants g
    (regularPairDualizingTrivial s hd H sq t reg z rz) N ampleN
    (large.trans_eq degree.symm)

include hd ample sq large moves in
/-- The actual complete system generates every stalk of the polarization. -/
theorem indexTwoPolarization_generates_of_noFixed : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(H, ⊤) → Γ(H, ⊤)) := by
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  have rank := indexTwoSectionCount s hd H ample sq
  letI : Nontrivial (globalSectionsOverField k s H) := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨a,ha⟩ := exists_ne (0 : globalSectionsOverField k s H)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a : Γ(H, ⊤))
  have reg := isRegularSection_of_eval_top_ne_zero H t ((Stacks.SheafOfModules.sectionsOfTop_eval_top H _).trans_ne ha)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  obtain ⟨b, _, rz⟩ := fixedCartier_regularSection s hd H ⟨a,ha⟩
    moves D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  let C := zeroScheme D.subscheme G (z.eval (op ⊤))
  let N := (Scheme.Modules.pullback C.subschemeι).obj G
  letI : Stacks.Ample.IsInvertibleModule C.subscheme N := isInvertible_pullbackObj C.subschemeι G
  have sep := indexTwoRegularPair_separates s hd H ample sq large t reg z rz
  have both := (quadricsRegularPairRestriction s hd H ample sq t reg z rz).1
  have first := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample sq 1 (by decide))).1
  exact recognitionGenerates_of_member H _ first
    (recognitionGenerates_of_member G _ both.of_comp
      (generatesStalks_id_of_surjectsOnDegreeTwo (C.subschemeι ≫ D.subschemeι ≫ s) N sep))

include hd ample sq large moves in
/-- All degree-two test schemes, including tangent directions, are separated
on the original polarized threefold. -/
theorem indexTwoPolarization_separates_of_noFixed : SurjectsOnDegreeTwo s H := by
  intro Z r hr degree
  letI := hr
  letI : IsIntegral X := (inferInstance : IsVariety k s).toIsIntegral
  by_contra fail
  let f := recognitionRestriction s H r
  let V := LinearMap.ker f
  let G₀ := (Scheme.Modules.pullback r).obj H
  letI : Stacks.Ample.IsInvertibleModule Z G₀ := isInvertible_pullbackObj r H
  have source := indexTwoSectionCount s hd H ample sq
  have target := recognitionPairSectionRank (r ≫ s) G₀ degree
  letI : Module.Finite k (globalSectionsOverField k s H) := Module.finite_of_finrank_pos (R := k) (by omega)
  letI : Module.Finite k (globalSectionsOverField k (r ≫ s) G₀) :=
    Module.finite_of_finrank_pos (R := k) (by omega)
  have total := f.finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range f)
  have targetRank : Module.finrank k (globalSectionsOverField k (r ≫ s)
      ((Scheme.Modules.pullback r).obj H)) = 2 := target
  have upper : Module.finrank k (LinearMap.range f) ≤ 2 := bound.trans_eq targetRank
  have positiveKernel : 0 < Module.finrank k V := by change 0 < Module.finrank k (LinearMap.ker f); omega
  letI : Nontrivial V := Module.nontrivial_of_finrank_pos positiveKernel
  obtain ⟨a,ha⟩ := exists_ne (0 : V)
  have an : a.1 ≠ 0 := fun eq => ha (Subtype.ext eq)
  let t := Stacks.SheafOfModules.sectionsOfTop H (a.1 : Γ(H, ⊤))
  have ht : t.eval (op ⊤) = a.1 := Stacks.SheafOfModules.sectionsOfTop_eval_top H _
  have reg := isRegularSection_of_eval_top_ne_zero H t (ht.trans_ne an)
  let D := zeroScheme X H (t.eval (op ⊤))
  let G := (Scheme.Modules.pullback D.subschemeι).obj H
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj D.subschemeι H
  have eD := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X H t).2 reg
  have gen := indexTwoPolarization_generates_of_noFixed s hd H ample sq large moves
  obtain ⟨b,hb,rz⟩ := fixedSubsystem_regularSection s hd H V
    (fun P prime dim => @fixedTest_kernelMoves k _ X Z s _ r hr degree H _ ample gen fail P prime dim) D eD
  let z := Stacks.SheafOfModules.sectionsOfTop G (pullbackGlobalSections D.subschemeι H b)
  have sep := indexTwoRegularPair_separates s hd H ample sq large t reg z rz
  have both := (quadricsRegularPairRestriction s hd H ample sq t reg z rz).1
  have first := (restriction_to_regular_member s H t reg (recognitionConstantRank s)
    (recognitionStructureCohomology s hd H ample sq 1 (by decide))).1
  exact fail (fixedTestFactor_of_pair s H r degree (t.eval (op ⊤)) b (by rw [ht]; exact a.2) hb z
    (Stacks.SheafOfModules.sectionsOfTop_eval_top G _) sep first both.of_comp)

end FanoThreefolds.PanelB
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

namespace FanoThreefolds.PanelB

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

/-- The complete linear system of a line bundle separating length-two schemes gives
a closed immersion into polynomial projective space of dimension h⁰−1 over the field.
Its pullback of all global linear forms is bijective. -/
theorem completePolynomialEmbedding_of_degreeTwo {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules)
    [Stacks.Ample.IsInvertibleModule X H] (n : ℕ) (count : Module.finrank k (globalSectionsOverField k s H) = (n + 1))
    (sep : SurjectsOnDegreeTwo s H) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k n), IsClosedImmersion j ∧
      j ≫ projToSpecCoeff k n = s ∧ Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k n) 1) ≅ H) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k n) 1)) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(H, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s H
  have rank : Module.finrank k Γ(H, ⊤) = (n + 1) := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(H, ⊤) rank
  have spans (x : Γ(H, ⊤)) : x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin (n + 1)) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have generated : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin (n + 1) => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s H _ spans (generatesStalks_id_of_surjectsOnDegreeTwo s H sep)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i : Fin (n + 1) => b i) generated s
  let M := projectiveSpaceTwistingSheaf n S
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom n S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ generated s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun i : Fin (n + 1) => b i) generated s
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom n S) := projectiveSpaceOver_isProper n S
  let T := fun i : ULift.{u} (Fin (n + 1)) => projectiveSpaceCoordSection n S i.down
  have pin (i : ULift.{u} (Fin (n + 1))) : e.hom.app ⊤ (pullbackSectionTop φ M (T i)) = b i.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he i.down
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span s
    (Stacks.Tag01VT.projectiveSpaceHom n S) φ hφ M H e T _ pin spans sep
  have surφ : Function.Surjective (pullbackGlobalSections φ M) := by
    intro x
    obtain ⟨z,hz⟩ := exists_eq_pullbackSectionTop_of_span s _ φ hφ M e T _ pin spans (e.hom.app ⊤ x)
    exact ⟨z, (pullbackGlobalSections_eq_pullbackSectionTop φ M z).trans
      (Scheme.Modules.hom_app_injective e (op ⊤) hz)⟩
  let m := (polynomialComparison k n).iso
  let j := φ ≫ m.hom
  let p := projToSpecCoeff k n
  let L : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) (1 : ℤ)
  let cmp : (Scheme.Modules.pullback m.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k n)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k n 1
  have fac : j ≫ m.inv = φ := by simp [j]
  have tri : j ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k n)).trans hφ)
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
  have sourceRank : Module.finrank k (globalSectionsOverField k p L) = (n + 1) := by
    refine (finrank_globalSectionsOverField k p L).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k n L 0).toLinearEquiv.finrank_eq.trans ?_)
    change Module.finrank k (twistCohomology k n 1 0) = (n + 1)
    rw [(twistCohomologyIsoHomogeneous k n 1 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    simp
  have targetRank : Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) = (n + 1) := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans
      ((finrank_cohomologyOverField_eq_of_iso k s pol 0).trans ((finrank_globalSectionsOverField k s H).symm.trans count))
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k p L) (by omega)
  letI := Module.finite_of_finrank_pos (R := k)
    (M := globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) (by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r)
    (sourceRank.trans targetRank.symm)).mpr sur, sur⟩

/-- Every primitive degree-five index-two threefold embeds by its complete polarization
in the actual polynomial six-space over the supplied base field. -/
theorem degreeFiveCompleteEmbeddingStatement_proved : DegreeFiveCompleteEmbeddingStatement.{u} := by
  intro k _ _ _ X s _ _ hd H invH hH ample square degree gen
  have seven := degreeFiveSectionCount s hd H ample square degree
  have free := degreeFiveNoFixedDivisor s hd H ample square degree gen.2
  have high : 3 ≤ selfIntersectionNumber k s (𝟙 X) 3 hd.le H := by rw [degree]; decide
  have separates := indexTwoPolarization_separates_of_noFixed s hd H ample square high free
  exact completePolynomialEmbedding_of_degreeTwo s H 6 seven separates

end FanoThreefolds.PanelB
end

section
universe u
open FanoThreefolds.PanelB

example : DegreeFiveCompleteEmbeddingStatement.{u} := degreeFiveCompleteEmbeddingStatement_proved.{u}

set_option maxRecDepth 6000 in
example : FanoThreefolds.PanelBAudit.ExpandedCompleteEmbedding.{u} :=
  degreeFiveCompleteEmbeddingStatement_proved.{u}

end
