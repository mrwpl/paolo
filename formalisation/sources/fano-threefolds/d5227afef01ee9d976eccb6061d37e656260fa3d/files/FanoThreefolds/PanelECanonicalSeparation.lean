import FanoThreefolds.PanelECompleteSystem
import FanoThreefolds.RecognitionPairKernel
import StacksFrontier.AlgebraicGeometry.Constructions.ProjChartCocycleMatch
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates
import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitComparisonSection
import FanoThreefolds.PanelECanonicalLengthTwo
import FanoThreefolds.PanelEImageGeometry
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.NormalizationDescent
import FanoThreefolds.PanelEAnticanonicalSectionCurve
import StacksFrontier.AlgebraicGeometry.Curves.StableContraction.TricanonicalEmbedding
import FanoThreefolds.PanelBDegreeFiveCoordinateRing
import StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff X_mem_one)
open Stacks.LinearSystemScheme
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private noncomputable abbrev variableSection (k : Type u) [Field k] (n : ℕ)
    (i : Fin (n+1)) :
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistGlobalSections (polyGrading k n) 1 :=
  degreeSection (polyGrading k n) 1 ⟨MvPolynomial.X i, X_mem_one k n i⟩

/-- The coordinate on a single standard chart equals the ratio of the two
actual sections, also when the test scheme has nilpotents. -/
private theorem test_coordinate_times_frame {k : Type u} [Field k] {n : ℕ}
    {T : Scheme.{u}} (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i j : Fin (n+1))
    (inside : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j) = ⊤) :
    pullbackGlobalSections g (twistingSheaf (polyGrading k n) 1) (variableSection k n i) =
      chartCoords g j inside i •
        pullbackGlobalSections g (twistingSheaf (polyGrading k n) 1) (variableSection k n j) := by
  let L : (AlgebraicGeometry.Proj (polyGrading k n)).Modules :=
    twistingSheaf (polyGrading k n) (1 : ℤ)
  let U := AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j)
  have key (v : Γ(L, ⊤)) :
      pullbackGlobalSections g L v =
        pullbackSectionHom g L U ⊤ inside.ge (L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op v) := by
    rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackSectionHom g L (by simp)]
    exact (pullbackSectionHom_map g L ⊤ U le_top ⊤ inside.ge (by simp) v).symm
  have ratio := Stacks.AlgebraicGeometry.ProjChartCocycleMatch.resTop_degreeSection_eq_smul
    (polyGrading k n) (X_mem_one k n i) (X_mem_one k n j)
  change pullbackGlobalSections g L _ = _ • pullbackGlobalSections g L _
  rw [key, key]
  change L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (variableSection k n i) =
    (AlgebraicGeometry.Proj.awayToSection (polyGrading k n) (MvPolynomial.X j)).hom
          (chartElem k n j i) • L.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
            (variableSection k n j) at ratio
  rw [ratio]
  exact pullbackSectionHom_smul _ _ _ _ _ _ _

private theorem test_coordinate_nv {k : Type u} [Field k] {n : ℕ} {T : Scheme.{u}}
    (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (i : Fin (n+1)) (x : T) :
    x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k n) 1))
      (pullbackGlobalSections g _ (variableSection k n i)) ↔
      g x ∈ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i) := by
  rw [← Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections]
  change g x ∈ Stacks.Ample.nonvanishingLocus _ _ ↔ _
  exact Set.ext_iff.mp
    (Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      (polyGrading k n) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n+1)) k)
      (d := 1) Nat.one_pos 1 ⟨MvPolynomial.X i, X_mem_one k n i⟩) (g x)

private theorem projectiveTest_scalar_of_rank_two {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (f : V →ₗ[k] W) (two : Module.finrank k W = 2) (fails : ¬ Function.Surjective f)
    (x : V) (nz : f x ≠ 0) (y : V) : ∃ b : k, b • f x = f y := by
  letI := Module.finite_of_finrank_pos (R := k) (M := W) (by omega)
  let a := f.rangeRestrict x
  have nz' : a ≠ 0 := fun e => nz (congrArg Subtype.val e)
  letI : Nontrivial (LinearMap.range f) := ⟨⟨a, 0, nz'⟩⟩
  have pos : 0 < Module.finrank k (LinearMap.range f) := Module.finrank_pos
  have lt : Module.finrank k (LinearMap.range f) < 2 := by
    have bound := Submodule.finrank_le (LinearMap.range f)
    by_contra! h
    have full : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq
      (le_antisymm bound (two.le.trans h))
    exact fails (LinearMap.range_eq_top.mp full)
  obtain ⟨b, eqn⟩ := exists_smul_eq_of_finrank_eq_one
    (show Module.finrank k (LinearMap.range f) = 1 by omega) nz' (f.rangeRestrict y)
  exact ⟨b, congrArg Subtype.val eqn⟩

private theorem coordinatePresentationCongr {k : Type u} [Field k] {n : ℕ} {T : Scheme.{u}}
    {h₁ h₂ : T ⟶ Spec (.of k)} {a b : Fin (n + 1) → Γ(T, ⊤)} (hs : h₁ = h₂) (hc : a = b)
    (ha : Ideal.span (Set.range a) = ⊤) (hb : Ideal.span (Set.range b) = ⊤) :
    coordMor h₁ a ha = coordMor h₂ b hb := by
  subst h₂
  subst b
  rfl

set_option maxHeartbeats 800000 in
private theorem projectiveTest_point_of_scalar_chart {k : Type u} [Field k] {n : ℕ}
    {T : Scheme.{u}} (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (j : Fin (n + 1))
    (inside : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j) = ⊤)
    (b : Fin (n + 1) → k) (pivot : b j = 1)
    (scalars : ∀ i, chartCoords g j inside i = structRingHom k (g ≫ projToSpecCoeff k n) (b i)) :
    ∃ w : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k n),
      w ≫ projToSpecCoeff k n = 𝟙 _ ∧ (g ≫ projToSpecCoeff k n) ≫ w = g := by
  let q := g ≫ projToSpecCoeff k n
  let d (i : Fin (n+1)) : Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).inv (b i)
  have spanD : Ideal.span (Set.range d) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j, rfl⟩)
      (by change IsUnit ((Scheme.ΓSpecIso (.of k)).inv (b j)); rw [pivot, map_one]; exact isUnit_one)
  have coords : (fun i => q.appTop (d i)) = chartCoords g j inside :=
    funext fun i => (scalars i).symm
  let h₀ := 𝟙 (Spec (.of k))
  have natural := comp_coordMor h₀ q d spanD
  have compare := coordinatePresentationCongr (Category.comp_id q) coords
    (span_range_comp_eq_top q d spanD) (span_range_chartCoords g j inside)
  have pEq : projToSpecCoeff k n = Stacks.LinearSystemScheme.projToSpec k n := by
    rw [projToSpecCoeff, Stacks.FiniteMorphismProjective.projZeroRingHom'_comp_algebraMap] <;> rfl
  have recover := eq_coordMor_chartCoords q g (congrArg (g ≫ ·) pEq.symm) j inside
  exact ⟨coordMor h₀ d spanD, (congrArg (coordMor h₀ d spanD ≫ ·) pEq).trans
    (coordMor_comp_projToSpec h₀ d spanD),
    natural.trans (compare.trans recover.symm)⟩

set_option maxHeartbeats 800000 in
/-- If the pullback of ambient linear forms on a length-two scheme fails to
span its sections, its actual morphism into projective space factors through
one original-field rational point. This is a scheme-theoretic factorization. -/
theorem projectiveTest_constant_of_nonseparation {k : Type u} [Field k] {n : ℕ}
    {T : Scheme.{u}} [Nonempty T] (g : T ⟶ AlgebraicGeometry.Proj (polyGrading k n))
    [IsProper (g ≫ projToSpecCoeff k n)]
    (length : IsZeroDimensionalOfDegree (g ≫ projToSpecCoeff k n) 2)
    (fails : ¬ Function.Surjective (pullbackSectionTop g (twistingSheaf (polyGrading k n) 1))) :
    ∃ w : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k n),
      w ≫ projToSpecCoeff k n = 𝟙 _ ∧ (g ≫ projToSpecCoeff k n) ≫ w = g := by
  classical
  let q := g ≫ projToSpecCoeff k n
  let L : (AlgebraicGeometry.Proj (polyGrading k n)).Modules :=
    twistingSheaf (polyGrading k n) (1 : ℤ)
  let M : T.Modules := (Scheme.Modules.pullback g).obj L
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k n)) L :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading k n) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k n) 1
  letI : Stacks.Ample.IsInvertibleModule T M := isInvertible_pullbackObj _ _
  let f := recognitionRestriction (projToSpecCoeff k n) L g
  let c := variableSection k n
  let v (i : Fin (n+1)) := pullbackGlobalSections g L (c i)
  have vf (i : Fin (n+1)) : v i = f (c i) := pullbackGlobalSections_eq_pullbackSectionTop g L _
  have chooseChart (x : T) : ∃ i : Fin (n+1), x ∈ Stacks.Ample.nonvanishingLocus M (v i) := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show g x ∈ ⨆ i : Fin (n+1), AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X i)
       from (Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top k n).ge (Set.mem_univ _))
    exact ⟨i, (test_coordinate_nv g i x).2 hi⟩
  let x := Classical.arbitrary T
  obtain ⟨j, hj⟩ := chooseChart x
  have nz : v j ≠ 0 := by
    intro h
    rw [h, Stacks.Ample.nonvanishingLocus_zero] at hj
    exact hj.elim
  have nzF : f (c j) ≠ 0 := fun h => nz ((vf j).trans h)
  have failsF : ¬ Function.Surjective f := fun onto => fails (fun y => by
    obtain ⟨x, hx⟩ := onto y
    exact ⟨x, hx⟩)
  have scale (i : Fin (n+1)) : ∃ b : k, (i = j → b = 1) ∧
      v i = structRingHom k q b • v j := by
    by_cases h : i = j
    · subst i
      exact ⟨1, fun _ => rfl, by rw [map_one, one_smul]⟩
    obtain ⟨b, eqn⟩ := projectiveTest_scalar_of_rank_two f
      (recognitionPairSectionRank q M length) failsF (c j) nzF (c i)
    refine ⟨b, fun e => (h e).elim, ?_⟩
    have h' : b • f (c j) = f (c i) := eqn
    let mul (r : Γ(T, ⊤)) (w : Γ(M, ⊤)) := r • w
    change mul (((Scheme.ΓSpecIso (.of k)).inv ≫ q.appLE ⊤ ⊤ _).hom b) (f (c j)) = f (c i) at h'
    rw [appLE_top_top_eq_appTop] at h'
    exact (vf i).trans (h'.symm.trans (congrArg (mul (structRingHom k q b)) (vf j).symm))
  choose b atPivot hscale using scale
  have topNV (x : T) : x ∈ Stacks.Ample.nonvanishingLocus M (v j) := by
    obtain ⟨i, hi⟩ := chooseChart x
    rw [hscale i] at hi
    exact Stacks.Ample.nonvanishingLocus_smul_subset M _ _ hi
  have inside : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen (polyGrading k n) (MvPolynomial.X j) = ⊤ :=
    eq_top_iff.mpr fun x _ => (test_coordinate_nv g j x).1 (topNV x)
  have framed := Stacks.NonvanishingSpelling.bijective_smul T M (v j)
    (W := ⊤) (show (⊤ : T.Opens) ≤ Stacks.NonvanishingOpen.nonvanishingOpen T M (v j) from fun x _ => topNV x)
  have idRes : M.presheaf.map (homOfLE (le_top : (⊤ : T.Opens) ≤ ⊤)).op (v j) = v j :=
    M.presheaf.map_id_apply _ _
  rw [idRes] at framed
  have scalars (i : Fin (n+1)) : chartCoords g j inside i = structRingHom k q (b i) :=
    framed.1 ((test_coordinate_times_frame g i j inside).symm.trans (hscale i))
  exact projectiveTest_point_of_scalar_chart g j inside b (atPivot j rfl) scalars

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors (IsEffectiveCartierDivisor divisorSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The curve-theoretic restriction to `L ⊗ i_*O_Z` and the actual pullback of
sections to the test scheme are related by isomorphisms on both ends. -/
theorem canonicalTest_restriction_iff (S : CohenMacaulayCurveSituation.{u})
    (Z : S.X.IdealSheafData) (L : S.X.Modules) [Stacks.Ample.IsInvertibleModule S.X L] :
    Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) ↔
      Function.Surjective (pullbackSectionTop Z.subschemeι L) := by
  refine ⟨S.surjective_pullbackSectionTop_subschemeι Z L, ?_⟩
  intro onto
  let N := Stacks.SheafOfModules.Invertible.tensorLeftIsoTensorRight S.X.presheaf S.X.ringCatSheaf.2 L
  let q := Stacks.AffineClosedUnion.unitToPushforwardStructureSheaf Z.subschemeι
  have nat : (Stacks.AffineClosedUnion.twistFunctor S.X L).map q =
      N.inv.app _ ≫ S.tensorDivisorQuotientMap Z L ≫ N.hom.app _ :=
    (NatIso.naturality_1 N q).symm
  let input := (Stacks.AffineClosedUnion.twistUnitIso L).symm ≪≫ (N.app _).symm ≪≫ S.tensorStructureSheafIso L
  let output := N.app (Stacks.Morphisms.pushforwardStructureSheaf Z.subschemeι) ≪≫
    Stacks.AffineClosedUnion.twistPushforwardIso Z.subschemeι L
  have square : Stacks.AffineClosedUnion.twistedUnit Z.subschemeι L =
      input.hom ≫ S.subschemeRestrictionπ Z L ≫ output.hom := by
    rw [Stacks.AffineClosedUnion.twistedUnit, nat]
    simp only [input, output, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      CohenMacaulayCurveSituation.subschemeRestrictionπ, Category.assoc, Iso.hom_inv_id_assoc] <;> rfl
  have hunit : pullbackSectionTop Z.subschemeι L =
      (Stacks.AffineClosedUnion.twistedUnit Z.subschemeι L).val.app (op ⊤) := by
    rw [Stacks.AffineClosedUnion.twistedUnit_eq_unit]; rfl
  intro y
  obtain ⟨x, hx⟩ := onto (output.hom.val.app (op ⊤) y)
  refine ⟨input.hom.val.app (op ⊤) x, Scheme.Modules.hom_app_injective output (op ⊤) ?_⟩
  rw [hunit, square] at hx
  exact hx

private theorem oneDegree_of_iso {k : Type u} [Field k] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of k)) [IsIso q] :
    letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
    Module.finrank k Γ(T, ⊤) = 1 := by
  letI : Algebra k Γ(T, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra
  letI : IsIso q.appTop := inferInstanceAs (IsIso (q.app ⊤))
  have bij : Function.Bijective (algebraMap k Γ(T, ⊤)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop)
  exact (AlgEquiv.ofBijective (Algebra.ofId k Γ(T, ⊤)) bij).toLinearEquiv.finrank_eq.symm.trans
    (Module.finrank_self k)

set_option maxHeartbeats 800000 in
/-- On an integral curve, the complete canonical series separates all
length-two tests if a map polarized by the dualizing bundle has a rational
point fibre that is a reduced Cartier point. No smoothness or Cartier
condition is imposed on the length-two schemes being separated. -/
theorem canonicalCurve_separates_of_singlePointFibre (S : CohenMacaulayCurveSituation.{u})
    [IsIntegral S.X] {n : ℕ} (j : S.X ⟶ AlgebraicGeometry.Proj (polyGrading S.k n))
    (triangle : j ≫ projToSpecCoeff S.k n = S.f)
    (canonical : (Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading S.k n) 1) ≅
      Stacks.Duality.dualizingSheafOverField S.f)
    (P : S.X.IdealSheafData) [IsEffectiveCartierDivisor P] [IsIso (P.subschemeι ≫ S.f)]
    (p : Spec (.of S.k) ⟶ AlgebraicGeometry.Proj (polyGrading S.k n))
    (fibre : IsPullback P.subschemeι (P.subschemeι ≫ S.f) j p) :
    SurjectsOnDegreeTwo S.f ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading S.k n) 1)) := by
  classical
  let O1 : (AlgebraicGeometry.Proj (polyGrading S.k n)).Modules :=
    twistingSheaf (polyGrading S.k n) (1 : ℤ)
  let L : S.X.Modules := (Scheme.Modules.pullback j).obj O1
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading S.k n)) O1 :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
      (polyGrading S.k n) (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading S.k n) 1
  letI : Stacks.Ample.IsInvertibleModule S.X L := isInvertible_pullbackObj _ _
  letI : Stacks.Ample.IsInvertibleModule S.X (divisorSheaf P) := Stacks.Divisors.isInvertible_divisorSheaf P
  have degP : invertibleCurveDegree S.k S.f S.dimension_one.le (divisorSheaf P) = 1 := by
    have eqn := invertibleCurveDegree_divisorSheaf_eq_finrank_globalSections S.k S.f S.dimension_one.le P
    exact eqn.trans (by exact_mod_cast oneDegree_of_iso (P.subschemeι ≫ S.f))
  apply S.surjectsOnDegreeTwo_of_forall_surjective_subschemeRestrictionπ L
  intro Z small _ two
  suffices onto : Function.Surjective ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) by
    intro y
    obtain ⟨x, hx⟩ := onto (cohomologyOverFieldZeroEquivSections S.k S.f _ y)
    let z := (cohomologyOverFieldZeroEquivSections S.k S.f L).symm x
    refine ⟨z, (cohomologyOverFieldZeroEquivSections S.k S.f _).injective ?_⟩
    rw [cohomologyOverFieldZeroEquivSections_cohomologyOverFieldMap]
    let π := S.subschemeRestrictionπ Z L
    have forget : π.app ⊤ x = ((S.subschemeRestrictionπ Z L).val.app (op ⊤)) x := rfl
    exact (congrArg (π.app ⊤) ((cohomologyOverFieldZeroEquivSections S.k S.f L).apply_symm_apply x)).trans
      (forget.trans hx)
  by_contra fail
  obtain ⟨Y, incl, dY, nY, _, badY⟩ :=
    canonicalLengthTwo_moves_through_point S Z small two L canonical fail P degP
  let e := Scheme.IdealSheafData.inclusion incl
  let i := Y.subschemeι
  let h := i ≫ S.f
  let hP := P.subschemeι ≫ S.f
  letI : IsIso hP := inferInstanceAs (IsIso (P.subschemeι ≫ S.f))
  letI : Epi hP := IsIso.epi_of_iso hP
  have he : e ≫ i = P.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι incl
  have heh : e ≫ h = hP := (Category.assoc e i S.f).symm.trans (congrArg (· ≫ S.f) he)
  letI : Nonempty Y.subscheme := ⟨e (inv hP (Classical.arbitrary (Spec (.of S.k))))⟩
  have over_eq : (i ≫ j) ≫ projToSpecCoeff S.k n = h :=
    (Category.assoc _ _ _).trans (congrArg (i ≫ ·) triangle)
  letI : IsProper ((i ≫ j) ≫ projToSpecCoeff S.k n) := over_eq.symm ▸ (inferInstanceAs (IsProper h))
  have test : IsZeroDimensionalOfDegree ((i ≫ j) ≫ projToSpecCoeff S.k n) 2 :=
    over_eq.symm ▸ (show IsZeroDimensionalOfDegree h 2 from ⟨dY, nY⟩)
  have badProj : ¬Function.Surjective (pullbackSectionTop (i ≫ j) O1) := fun onto =>
    badY ((canonicalTest_restriction_iff S Y L).2 (surjective_sectionPullback_toImage_of_comp i j O1 onto))
  obtain ⟨w, _, hw⟩ := projectiveTest_constant_of_nonseparation (i ≫ j) test badProj
  rw [over_eq] at hw
  have pw : hP ≫ w = P.subschemeι ≫ j := by
    calc hP ≫ w = (e ≫ h) ≫ w := congrArg (· ≫ w) heh.symm
         _ = P.subschemeι ≫ j := by rw [Category.assoc, hw, ← Category.assoc, he]
  have wp : w = p := (cancel_epi hP).mp (pw.trans fibre.w)
  obtain ⟨lift, left, right⟩ := fibre.exists_lift i h (hw.symm.trans (congrArg (h ≫ ·) wp))
  have hi : h ≫ (inv hP ≫ P.subschemeι) = i := by
    rw [← right, Category.assoc, IsIso.hom_inv_id_assoc, left]
  letI : Mono h := mono_of_mono_fac hi
  let back := inv hP ≫ e
  have hb : back ≫ h = 𝟙 _ := by change (inv hP ≫ e) ≫ h = _; rw [Category.assoc, heh, IsIso.inv_hom_id]
  letI : IsIso h := ⟨back, (cancel_mono h).mp (by rw [Category.assoc, hb, Category.comp_id, Category.id_comp]), hb⟩
  have dy1 : S.subschemeDegree Y = 1 := oneDegree_of_iso h
  omega

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Divisors (IsEffectiveCartierDivisor)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem inverse_generic_stalk {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (one : degreeOver f = 1) :
    IsBirational f := by
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  letI := (dominantFunctionFieldMap f).toAlgebra
  have bij : Function.Bijective (dominantFunctionFieldMap f) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank Y.functionField X.functionField = 1 from one)
  have castBack {a b : Y} (h : a = b)
      (m : Y.presheaf.stalk a ⟶ X.presheaf.stalk (genericPoint X))
      (hb : Function.Bijective (h ▸ m : Y.presheaf.stalk b ⟶ X.presheaf.stalk (genericPoint X)).hom) :
      Function.Bijective m.hom := by
    cases h
    exact hb
  have hg : f (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  letI : IsIso (f.stalkMap (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (castBack hg _ bij)
  exact isBirational_of_isIso_stalkMap_genericPoint f

private theorem pointFibre_postcomp_mono {D C Q Y A : Scheme.{u}}
    {a : D ⟶ C} {q : D ⟶ Q} {f : C ⟶ Y} {p : Q ⟶ Y}
    (square : IsPullback a q f p) (i : Y ⟶ A) [Mono i] :
    IsPullback a q (f ≫ i) (p ≫ i) := by
  refine IsPullback.mk' (by simpa only [Category.assoc] using congrArg (· ≫ i) square.w) ?_ ?_
  · intro W b c h h'
    exact square.hom_ext h h'
  · intro W b c h
    exact square.exists_lift b c ((cancel_mono i).1 (by simpa only [Category.assoc] using h))

set_option maxHeartbeats 800000 in
/-- Across the original field a degree-one finite polarized morphism of an
integral Gorenstein curve to its projective image separates every length-two
test by the full canonical system, including tests supported at singular
points. The target curve is allowed to be nonnormal. -/
theorem birationalCanonicalCurve_separates (S : CohenMacaulayCurveSituation.{u})
    [IsAlgClosed S.k] [IsIntegral S.X] {Y : Scheme.{u}} [IsIntegral Y]
    (f : S.X ⟶ Y) [IsFinite f] [IsDominant f] (one : degreeOver f = 1)
    {n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading S.k n)) [IsClosedImmersion i]
    (structureMap : (f ≫ i) ≫ projToSpecCoeff S.k n = S.f)
    (canonical : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading S.k n) 1) ≅
      Stacks.Duality.dualizingSheafOverField S.f) :
    SurjectsOnDegreeTwo S.f ((Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading S.k n) 1)) := by
  classical
  letI := S.isCurve
  letI : Finite (irreducibleComponents S.X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents Y) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  obtain ⟨V, dense, good⟩ := exists_dense_open_isIso_morphismRestrict_of_isBirational f
    (inverse_generic_stalk f one) (Or.inl (inferInstance : QuasiCompact f))
      (Or.inl ⟨inferInstance, inferInstance⟩)
  letI : IsIso (f ∣_ V) := good
  let U := f ⁻¹ᵁ V
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  have nonemptyU : (U : Set S.X).Nonempty := by
    obtain ⟨y,hy⟩ := dense.nonempty
    obtain ⟨x,hx⟩ := f.surjective y
    exact ⟨x, (show f x ∈ V from hx.symm ▸ hy)⟩
  obtain ⟨x, member, regular, closed⟩ := exists_closedPoint_smoothAt_mem S.k S.f U.isOpen nonemptyU
  let P := (pointOfClosedPoint S.f x closed).ker
  let q := P.subschemeι ≫ S.f
  letI : IsIso q := isIso_subschemeι_ker_pointOfClosedPoint_comp S.k S.f closed
  have close : Closeds.closure ({x} : Set S.X) = ⟨{x}, closed⟩ := by
    apply Closeds.ext
    exact closed.closure_eq
  letI : IsEffectiveCartierDivisor P := by
    change IsEffectiveCartierDivisor (pointOfClosedPoint S.f x closed).ker
    rw [ker_pointOfClosedPoint_eq_vanishingIdeal S.k S.f closed, close]
    exact isEffectiveCartierDivisor_vanishingIdeal_of_smoothAt S.k S.f closed regular
  have contained : Set.range P.subschemeι ⊆ Set.range U.ι := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Opens.range_ι]
    change ((pointOfClosedPoint S.f x closed).ker.support : Set S.X) ⊆ U
    rw [support_ker_pointOfClosedPoint S.k S.f closed, close]
    exact Set.singleton_subset_iff.mpr member
  let z := IsOpenImmersion.lift U.ι P.subschemeι contained
  have hz : z ≫ U.ι = P.subschemeι := IsOpenImmersion.lift_fac _ _ _
  let y := inv q ≫ z ≫ (f ∣_ V)
  have localSquare : IsPullback z q (f ∣_ V) y :=
    IsPullback.of_vert_isIso ⟨by simp only [y, IsIso.hom_inv_id_assoc]⟩
  have lifted := localSquare.paste_horiz (isPullback_morphismRestrict f V).flip
  change IsPullback (z ≫ U.ι) q f (y ≫ V.ι) at lifted
  rw [hz] at lifted
  exact canonicalCurve_separates_of_singlePointFibre S (f ≫ i) structureMap canonical P
    ((y ≫ V.ι) ≫ i) (pointFibre_postcomp_mono lifted i)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cutFiniteToImage {C Y : Scheme.{u}} (h : C ⟶ Y) [IsFinite h] :
    IsFinite h.toImage := by
  letI : IsFinite (h.toImage ≫ h.imageι) := h.toImage_imageι.symm ▸ (inferInstanceAs (IsFinite h))
  exact IsFinite.of_comp h.toImage h.imageι

private theorem genericFieldDegreeOfBijective {K L : Type u} [Field K] [Field L]
    (φ : K →+* L) (bij : Function.Bijective φ) :
    letI := φ.toAlgebra
    Module.finrank K L = 1 := by
  letI := φ.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr bij

/-- For a finite map from an integral scheme which is a closed immersion over an open
that it meets, the finite map to its actual scheme-theoretic image has degree one. -/
theorem degreeOne_toImage_of_closed_on_open {C Y : Scheme.{u}} [IsIntegral C]
    (h : C ⟶ Y) [IsFinite h] (U : Y.Opens) (closedU : IsClosedImmersion (h ∣_ U))
    (meet : ∃ c : C, h c ∈ U) :
    letI : IsIntegral h.image := Stacks.Chow.isIntegral_image h
    letI : LocallyOfFiniteType h.toImage :=
      ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType h.toImage).mp (cutFiniteToImage h)).2
    degreeOver h.toImage = 1 := by
  letI : IsIntegral h.image := Stacks.Chow.isIntegral_image h
  letI : IsFinite h.toImage := cutFiniteToImage h
  let a := h.toImage
  let i := h.imageι
  let V := i ⁻¹ᵁ U
  have factor : a ≫ i = h := h.toImage_imageι
  letI : IsClosedImmersion ((a ≫ i) ∣_ U) := factor.symm ▸ closedU
  letI : IsClosedImmersion ((a ∣_ V) ≫ (i ∣_ U)) :=
    morphismRestrict_comp a i U ▸ (inferInstanceAs (IsClosedImmersion ((a ≫ i) ∣_ U)))
  letI : IsClosedImmersion (a ∣_ V) := IsClosedImmersion.of_comp_isClosedImmersion _ (i ∣_ U)
  letI : IsDominant a := inferInstanceAs (IsDominant h.toImage)
  letI : Surjective a := surjective_of_isIntegralHom_of_isDominant a
  letI : Surjective (a ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict a V).flip (inferInstanceAs (Surjective a))
  have hIso : IsIso (a ∣_ V) := isIso_of_isClosedImmersion_of_surjective _
  obtain ⟨c, hc⟩ := meet
  have point : a c ∈ V := by
    change i (a c) ∈ U
    rwa [← Scheme.Hom.comp_apply, factor]
  have src : genericPoint C ∈ a ⁻¹ᵁ V :=
    (genericPoint_specializes c).mem_open (a ⁻¹ᵁ V).isOpen point
  have tgt : genericPoint h.image ∈ V := (genericPoint_specializes (a c)).mem_open V.isOpen point
  have bir : IsBirational a := isBirational_of_isIso_morphismRestrict a V hIso
    (fun x hx => by rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx; exact hx ▸ src)
    (fun y hy => by rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hy; exact hy ▸ tgt)
  exact genericFieldDegreeOfBijective (dominantFunctionFieldMap a)
    (Stacks.Chow.bijective_dominantFunctionFieldMap_of_isBirational a bir)

/-- A closed integral subscheme meeting the inverse image of an isomorphism open
maps with degree one to its scheme-theoretic image. -/
theorem degreeOne_closedCut_on_iso_open {C X Y : Scheme.{u}} [IsIntegral C]
    (c : C ⟶ X) [IsClosedImmersion c] (f : X ⟶ Y) [IsFinite f]
    (U : Y.Opens) (good : IsIso (f ∣_ U)) (meet : ∃ x : C, f (c x) ∈ U) :
    letI : IsIntegral (c ≫ f).image := Stacks.Chow.isIntegral_image (c ≫ f)
    letI : LocallyOfFiniteType (c ≫ f).toImage :=
      ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mp (cutFiniteToImage (c ≫ f))).2
    degreeOver (c ≫ f).toImage = 1 := by
  letI := good
  exact degreeOne_toImage_of_closed_on_open (c ≫ f) U
    (by rw [morphismRestrict_comp]; infer_instance) meet

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem topSurj_of_sections {X T : Scheme.{u}} (r : T ⟶ X) (L : X.Modules)
    (sur : Function.Surjective (pullbackGlobalSections r L)) :
    Function.Surjective (pullbackSectionTop r L) := by
  intro y
  obtain ⟨x, hx⟩ := sur y
  exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop r L x).symm.trans hx⟩

private theorem composeTopSurj {X D C : Scheme.{u}} (j : C ⟶ D) (i : D ⟶ X)
    (H : X.Modules) (hi : Function.Surjective (pullbackSectionTop i H))
    (hj : Function.Surjective (pullbackSectionTop j ((Scheme.Modules.pullback i).obj H))) :
    Function.Surjective (pullbackSectionTop (j ≫ i) H) := by
  let e := (Scheme.Modules.pullbackComp j i).app H
  intro y
  obtain ⟨a, ha⟩ := hj (e.inv.val.app (op ⊤) y)
  obtain ⟨b, hb⟩ := hi a
  refine ⟨b, Scheme.Modules.inv_app_injective e (op ⊤) ?_⟩
  exact (pullbackSectionTop_comp j i H b).trans ((congrArg (pullbackSectionTop j _) hb).trans ha)

set_option maxHeartbeats 700000 in
private theorem separates_on_good_integral_cut {k : Type u} [Field k] [IsAlgClosed k]
    {C X Y : Scheme.{u}} (c : C ⟶ X) [IsClosedImmersion c] [IsIntegral C]
    (q : C ⟶ Spec (.of k)) [IsProper q] (dc : topologicalKrullDim C = 1)
    (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (good : IsIso (f ∣_ U)) (meet : ∃ x : C, f (c x) ∈ U)
    {n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (tri : (c ≫ f ≫ i) ≫ projToSpecCoeff k n = q)
    (H : X.Modules) (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k n) 1) ≅ H)
    (canonical : (Scheme.Modules.pullback c).obj H ≅ Stacks.Duality.dualizingSheafOverField q) :
    SurjectsOnDegreeTwo q ((Scheme.Modules.pullback c).obj H) := by
  classical
  letI : IsCurve k q := (isCurve_iff k q).2 ⟨{
    toIsIntegral := inferInstance
    toIsSeparated := IsProper.toIsSeparated (f := q)
    toLocallyOfFiniteType := IsProper.toLocallyOfFiniteType (f := q)
    toQuasiCompact := ⟨fun _ _ hU => q.isProperMap.isCompact_preimage hU⟩ }, dc⟩
  letI := fixedConstants_iso q (recognitionConstantRank q)
  let S : CohenMacaulayCurveSituation.{u} := { k := k, X := C, f := q, dimension_one := dc }
  let h := c ≫ f
  let a := h.toImage
  let m := h.imageι
  letI : IsIntegral h.image := Stacks.Chow.isIntegral_image h
  letI : IsFinite h := inferInstanceAs (IsFinite (c ≫ f))
  have fac : a ≫ m = c ≫ f := h.toImage_imageι
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion h.ker.subschemeι)
  letI : IsFinite (a ≫ m) := fac.symm ▸ (inferInstanceAs (IsFinite (c ≫ f)))
  letI : IsFinite a := IsFinite.of_comp a m
  letI : LocallyOfFiniteType a :=
    ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType a).mp (inferInstanceAs (IsFinite a))).2
  letI : IsDominant a := inferInstanceAs (IsDominant h.toImage)
  have deg : degreeOver a = 1 := degreeOne_closedCut_on_iso_open c f U good meet
  have eqm : a ≫ (m ≫ i) = c ≫ (f ≫ i) := by
    rw [← Category.assoc, fac, Category.assoc]
  let T : (AlgebraicGeometry.Proj (polyGrading k n)).Modules := twistingSheaf (polyGrading k n) 1
  let cmp := (Scheme.Modules.pullbackCongr eqm).app T ≪≫
    ((Scheme.Modules.pullbackComp c (f ≫ i)).app T).symm ≪≫ (Scheme.Modules.pullback c).mapIso pol
  have triangle : (a ≫ (m ≫ i)) ≫ projToSpecCoeff k n = q :=
    (congrArg (· ≫ projToSpecCoeff k n) eqm).trans tri
  exact surjectsOnDegreeTwo_of_iso cmp
    (birationalCanonicalCurve_separates S a deg (m ≫ i) triangle (cmp ≪≫ canonical))

set_option maxHeartbeats 900000 in
/-- On an actual regular anticanonical pair with integral curve meeting the
isomorphism locus of the finite map to the threefold image, every contained
length-two subscheme imposes two independent conditions on the original
threefold sections. The test and the curve may be singular. -/
theorem anticanonicalRegularPair_separates_test {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dx : topologicalKrullDim X = 3) (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle s)) (ample : Scheme.Modules.IsAmple X H)
    (f : X ⟶ Y) [IsFinite f] (U : Y.Opens) (good : IsIso (f ∣_ U))
    {n : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion i]
    (tri : (f ≫ i) ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k n) 1) ≅ H)
    (t : H.sections) (reg : IsRegularSection _ _ t) :
    let D := zeroScheme X H (t.eval (op ⊤))
    let b := D.subschemeι
    let G := (Scheme.Modules.pullback b).obj H
    letI := isInvertible_pullbackObj b H
    ∀ (z : G.sections), IsRegularSection _ _ z →
      let C := zeroScheme D.subscheme G (z.eval (op ⊤))
      let c := C.subschemeι ≫ b
      topologicalKrullDim C.subscheme = 1 → IsIntegral C.subscheme →
      (∃ x : C.subscheme, f (c x) ∈ U) →
      ∀ {Z : Scheme.{u}} (r : Z ⟶ X), IsClosedImmersion r →
        IsZeroDimensionalOfDegree (r ≫ s) 2 →
        (∃ v : Z ⟶ C.subscheme, v ≫ c = r) → Function.Surjective (pullbackSectionTop r H) := by
  classical
  intro D b G
  letI : Stacks.Ample.IsInvertibleModule D.subscheme G := isInvertible_pullbackObj b H
  intro z hz C c dc integral meet Z r closed length factor
  letI : IsIntegral C.subscheme := integral
  let j := C.subschemeι
  let q := j ≫ b ≫ s
  letI : IsProper q := inferInstanceAs (IsProper (C.subschemeι ≫ D.subschemeι ≫ s))
  letI : IsClosedImmersion c := inferInstanceAs (IsClosedImmersion (C.subschemeι ≫ D.subschemeι))
  have cq : c ≫ s = q := Category.assoc j b s
  have cp : (c ≫ (f ≫ i)) ≫ projToSpecCoeff k n = q :=
    (Category.assoc c (f ≫ i) _).trans ((congrArg (c ≫ ·) tri).trans cq)
  obtain ⟨cutω⟩ := anticanonicalSectionCurveDualizing s dx H anti ample t reg z hz dc integral
  let ω := ((Scheme.Modules.pullbackComp j b).app H).symm ≪≫ cutω
  have sep := separates_on_good_integral_cut c q dc f U good meet i cp H pol ω
  obtain ⟨resD, resC⟩ := anticanonicalPairPowerRestrictions s dx H anti ample t reg z hz 1
  have liftD := topSurj_of_sections b H (DegreeOneResume.restrictionSurjectiveOfIso b
    (Stacks.Ample.tensorPowModuleOneIso X H) resD)
  have liftC := topSurj_of_sections j G (DegreeOneResume.restrictionSurjectiveOfIso j
    (Stacks.Ample.tensorPowModuleOneIso D.subscheme G) resC)
  have lift : Function.Surjective (pullbackSectionTop c H) := composeTopSurj j b H liftD liftC
  obtain ⟨v, hv⟩ := factor
  letI : IsClosedImmersion (v ≫ c) := hv.symm ▸ closed
  have hvClosed := IsClosedImmersion.of_comp_isClosedImmersion v c
  have lv : IsZeroDimensionalOfDegree (v ≫ q) 2 := by
    rwa [← cq, ← Category.assoc, hv]
  have restricted := sep Z v hvClosed lv
  rw [← hv]
  exact composeTopSurj v c H lift restricted

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 500000 in
/-- A failed length-two restriction on the original polarized scheme factors
through the residue-field scheme of an actual closed point of projective space.
The factorization holds on the whole length-two test. -/
theorem failedPolarizedTest_overClosedPoint {k : Type u} [Field k] {X Z : Scheme.{u}}
    {n : ℕ} (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules)
    (g : X ⟶ AlgebraicGeometry.Proj (polyGrading k n)) (tri : g ≫ projToSpecCoeff k n = s)
    (pol : (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k n) 1) ≅ H)
    (r : Z ⟶ X) [IsClosedImmersion r] (len : IsZeroDimensionalOfDegree (r ≫ s) 2)
    (fails : ¬ Function.Surjective (pullbackSectionTop r H)) :
    let P := AlgebraicGeometry.Proj (polyGrading k n)
    ∃ y : P, IsClosed ({y} : Set P) ∧
      ∃ a : Z ⟶ Spec (P.residueField y), r ≫ g = a ≫ P.fromSpecResidueField y := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k n)
  let t := r ≫ s
  let L := twistingSheaf (polyGrading k n) (1 : ℤ)
  letI : IsProper t := inferInstanceAs (IsProper (r ≫ s))
  letI : IsFinite t := isFinite_of_isProper_of_topologicalKrullDim_le_zero t len.1
  letI : Nonempty Z := by
    by_contra empty
    letI : IsEmpty Z := not_nonempty_iff.mp empty
    letI : Algebra k Γ(Z,⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom.toAlgebra
    have eq := finrank_globalSections_eq_finsum_finrank_stalk k t
    have two : Module.finrank k Γ(Z,⊤) = 2 := len.2
    simp only [finsum_of_isEmpty] at eq
    omega
  have tr : (r ≫ g) ≫ projToSpecCoeff k n = t := (Category.assoc ..).trans (congrArg (r ≫ ·) tri)
  letI : IsProper ((r ≫ g) ≫ projToSpecCoeff k n) := tr.symm ▸ inferInstanceAs (IsProper t)
  have failO : ¬ Function.Surjective (pullbackSectionTop (r ≫ g) L) := fun sur =>
    fails (PanelB.degreeFiveRestrictionSurjectiveOfIso r pol (surjective_sectionPullback_toImage_of_comp r g L sur))
  obtain ⟨w,hw,fac⟩ := projectiveTest_constant_of_nonseparation (r ≫ g) (tr.symm ▸ len) failO
  letI : IsProper (projToSpecCoeff k n) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k n
  letI : IsClosedImmersion w := isClosedImmersion_of_comp_eq_id (projToSpecCoeff k n) w hw
  let y := w (IsLocalRing.closedPoint k)
  have closed : IsClosed ({y} : Set P) := by
    rw [show ({y} : Set P) = w '' {IsLocalRing.closedPoint k} from Set.image_singleton.symm]
    exact w.isClosedMap _ isClosed_singleton
  let h := Scheme.descResidueField (Scheme.stalkClosedPointTo w)
  refine ⟨y,closed,t ≫ Spec.map h,?_⟩
  rw [tr] at fac
  change r ≫ g = (t ≫ Spec.map h) ≫ P.fromSpecResidueField y
  rw [Category.assoc,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
  exact fac.symm

end FanoThreefolds.PanelE
end
