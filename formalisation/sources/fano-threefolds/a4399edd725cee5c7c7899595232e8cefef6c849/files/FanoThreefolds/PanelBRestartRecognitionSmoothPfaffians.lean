import FanoThreefolds.PanelBLinearSubstitution
import FanoThreefolds.PanelBPluckerChartIdeal
import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
import StacksFrontier.AlgebraicGeometry.ProjTwistPowers.Clause
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjectiveCoordinates
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineProperties
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Variety.Projective.RegularProjectiveSpace
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.RingTheory.LocalRing.CotangentQuotient

section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.IdealOfClosedSubscheme (idealOfClosedSubscheme)

universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Generators of the actual homogeneous ideal of a closed subscheme give generators of its
ideal sheaf. On each coordinate open every section of the kernel is the dehomogenization of
a homogeneous numerator in the full ideal; conversely each generator's fraction is in the kernel. -/
theorem ker_eq_equations_of_homogeneous_generators {k : Type u} [Field k] {Y : Scheme.{u}} {n d : ℕ}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k n)) [IsClosedImmersion j]
    {ι : Type*} (Q : ι → polyGrading k n d)
    (hgen : idealOfClosedSubscheme (polyGrading k n) j = Ideal.span (Set.range fun i => (Q i).val)) :
    j.ker = ⨆ i, equationIdeal n d (Q i) := by
  classical
  let A := polyGrading k n
  let U (t : Fin (n+1)) : (AlgebraicGeometry.Proj A).affineOpens :=
    ⟨Proj.basicOpen A (X t), isAffineOpen_basicOpen_X (R := k) t⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U (iSup_basicOpen_X_eq_top k n)
  intro t
  let φ := (sectionsChartEquiv k t).toRingHom.comp (dehomCoeff k t)
  let J : Ideal Γ(AlgebraicGeometry.Proj A, (U t).1) := ⨆ i, Ideal.span {φ (Q i).val}
  have rhs : (⨆ i, equationIdeal n d (Q i)).ideal (U t) = J := by
    rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply]
    exact iSup_congr fun i => equationIdeal_chart t (Q i)
  have contains : idealOfClosedSubscheme A j ≤ Ideal.comap φ J := by
    rw [hgen, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact (le_iSup (fun l => Ideal.span {φ (Q l).val}) i) (Ideal.subset_span (Set.mem_singleton _))
  rw [Scheme.Hom.ker_apply, rhs]
  change RingHom.ker (j.app (Proj.basicOpen A (X t))).hom = J
  apply le_antisymm
  · intro s hs
    obtain ⟨m,c,hc,hfrac⟩ := (ProjectiveSpectrum.Proj.projectiveSpace_mem_ker_app_basicOpen_iff
      k (n+1) j t s).1 hs
    have repr : φ c.val = s := (sectionsChartEquiv_dehomCoeff k t m c.val c.property).trans hfrac
    rw [← repr]
    exact contains hc
  · apply iSup_le
    intro i
    refine Ideal.span_le.mpr ?_
    rintro x rfl
    refine (ProjectiveSpectrum.Proj.projectiveSpace_mem_ker_app_basicOpen_iff k (n+1) j t _).2 ?_
    have hd : (Q i).val ∈ A (d • 1) := by simpa [A] using (Q i).property
    refine ⟨d, ⟨(Q i).val, hd⟩, ?_, (sectionsChartEquiv_dehomCoeff k t d (Q i).val hd).symm⟩
    have generator : (Q i).val ∈ idealOfClosedSubscheme (polyGrading k n) j := by
      rw [hgen]
      exact Ideal.subset_span ⟨i,rfl⟩
    exact generator

/-- The five ordinary polynomial Pfaffians in the linear entries give exactly the five
scheme-theoretic zero ideals of the Plücker presentation on the supplied P⁶. -/
theorem ker_eq_presentationIdeal_of_pfaffian_generators {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (b : Fin 10 → One k 6)
    (hgen : idealOfClosedSubscheme (polyGrading k 6) j =
      Ideal.span (Set.range (Plucker.five fun i => (b i).val))) : j.ker = presentationIdeal b := by
  apply ker_eq_equations_of_homogeneous_generators j (fun i => restrictForm b (pluckerQuadrics k i))
  have equal : (fun i => (restrictForm b (pluckerQuadrics k i)).val) = Plucker.five (fun i => (b i).val) := by
    funext i
    exact Plucker.aeval_quadric (fun i => (b i).val) i
  rw [equal]
  exact hgen

end FanoThreefolds.PanelB.LinearSection
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra FanoThreefolds.recognitionDivisorInvertible
variable {k : Type u} [Field k]

noncomputable def entryIdeal (b : Fin 10 → One k 6) :
    (AlgebraicGeometry.Proj (polyGrading k 6)).IdealSheafData :=
  ⨆ i, equationIdeal 6 1 (b i)

/-- Each Pfaffian belongs scheme-theoretically to the square of the ideal of all ten
entries. The calculation uses the affine dehomogenizations of the actual equations. -/
theorem pfaffians_le_entry_square (b : Fin 10 → One k 6) :
    presentationIdeal b ≤ entryIdeal b ^ 2 := by
  let U (t : Fin 7) : (AlgebraicGeometry.Proj (polyGrading k 6)).affineOpens :=
    ⟨Proj.basicOpen (polyGrading k 6) (X t),isAffineOpen_basicOpen_X (R := k) t⟩
  apply Scheme.IdealSheafData.le_of_iSup_eq_top U (iSup_basicOpen_X_eq_top k 6)
  intro t
  let J := (entryIdeal b).ideal (U t)
  let φ := (sectionsChartEquiv k t).toRingHom.comp (dehomCoeff k t)
  have lin (i : Fin 10) : φ (b i).val ∈ J := by
    apply (Scheme.IdealSheafData.le_def.mp
      (le_iSup (fun i => equationIdeal 6 1 (b i)) i)) (U t)
    rw [equationIdeal_chart t]
    exact Ideal.subset_span (Set.mem_singleton _)
  have minor (a c d e f g : Fin 10) :
      φ (b a).val * φ (b c).val - φ (b d).val * φ (b e).val + φ (b f).val * φ (b g).val ∈ J ^ 2 := by
    rw [pow_two]
    exact Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_mul (lin a) (lin c))
      (Ideal.mul_mem_mul (lin d) (lin e))) (Ideal.mul_mem_mul (lin f) (lin g))
  change (⨆ i : Fin 5, equationIdeal 6 2 (restrictForm b (pluckerQuadrics k i))).ideal (U t) ≤ J ^ 2
  rw [Scheme.IdealSheafData.ideal_iSup,iSup_apply]
  apply iSup_le
  intro q
  rw [equationIdeal_chart]
  apply Ideal.span_le.mpr
  rintro _ rfl
  change φ ((substitution b) (pluckerQuadrics k q).val) ∈ J ^ 2
  have equation : (substitution b) (pluckerQuadrics k q).val =
      Plucker.five (fun i => (b i).val) q := Plucker.aeval_quadric (fun i => (b i).val) q
  rw [equation]
  have mapped (a c d e f g : Fin 10) :
      φ ((b a).val * (b c).val - (b d).val * (b e).val + (b f).val * (b g).val) ∈ J ^ 2 := by
    simpa only [map_add,map_sub,map_mul] using minor a c d e f g
  fin_cases q
  · exact mapped 0 7 1 5 2 4
  · exact mapped 0 8 1 6 3 4
  · exact mapped 0 9 2 6 3 5
  · exact mapped 1 9 2 8 3 7
  · exact mapped 4 9 5 8 6 7

/-- Failure to span the linear forms produces a nonzero vector over the original field
at which all entries vanish. -/
theorem exists_null_vector (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) ≠ ⊤) :
    ∃ (c : Fin 7 → k) (a : Fin 7), c a ≠ 0 ∧ ∀ i, MvPolynomial.eval c (b i).val = 0 := by
  let S := Submodule.span k (Set.range b)
  obtain ⟨f,hf,hS⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (p := S) (lt_top_iff_ne_top.mpr hb) inferInstance
  let c (a : Fin 7) := f (variableForm k 6 a)
  have ev : (MvPolynomial.aeval c).toLinearMap.comp (polyGrading k 6 1).subtype = f := by
    apply (variableBasis k 6).ext
    intro a
    rw [variableBasis_apply]
    exact MvPolynomial.aeval_X c a
  have nonzero : ∃ a, c a ≠ 0 := by
    by_contra! all
    apply hf
    apply (variableBasis k 6).ext
    intro i
    simpa [variableBasis_apply] using all i
  obtain ⟨a,ha⟩ := nonzero
  refine ⟨c,a,ha,fun i => ?_⟩
  change ((MvPolynomial.aeval c).toLinearMap.comp (polyGrading k 6 1).subtype) (b i) = 0
  rw [ev]
  have mem : f (b i) ∈ S.map f := ⟨b i, Submodule.subset_span (Set.mem_range_self i), rfl⟩
  rwa [hS,Submodule.mem_bot] at mem

private theorem entry_support_iff (L : One k 6) (x : AlgebraicGeometry.Proj (polyGrading k 6)) :
    x ∈ (equationIdeal 6 1 L).support ↔ x ∉ Proj.basicOpen (polyGrading k 6) L.val := by
  classical
  let P := AlgebraicGeometry.Proj (polyGrading k 6)
  let T : P.Modules := twistingSheaf (polyGrading k 6) (1 : ℤ)
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf _
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 6) _
  let z := degreeSection (polyGrading k 6) 1 L
  have a := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme T z x
  have c : x ∈ Stacks.Ample.nonvanishingLocus T z ↔ x ∈ Proj.basicOpen (polyGrading k 6) L.val := by
    apply Stacks.AlgebraicGeometry.ProjTwistPowers.mem_nonvanishingLocus_degreeSection_iff_of_eq
      (polyGrading k 6) (mul_one 1).symm L
    rw [Stacks.AlgebraicGeometry.ProjTwistPowers.whereInvertible_one_eq_top _
      (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top _ k)]
    trivial
  change x ∈ (zeroScheme _ T z).supportSet ↔ _
  tauto

/-- The common zero of a nonspanning family is an actual rational point of the supplied
polynomial projective space. Nonemptiness after extending the field is unnecessary. -/
theorem exists_closed_vertex (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) ≠ ⊤) :
    ∃ p : Spec (.of k) ⟶ AlgebraicGeometry.Proj (polyGrading k 6),
      p ≫ projToSpecCoeff k 6 = 𝟙 _ ∧ IsClosed ({p (IsLocalRing.closedPoint k)} : Set _) ∧
      p (IsLocalRing.closedPoint k) ∈ (entryIdeal b).support := by
  classical
  obtain ⟨v,t,ht,hv⟩ := exists_null_vector b hb
  let S := Spec (.of k)
  let I : S ⟶ S := 𝟙 _
  let κ := Stacks.LinearSystemScheme.structRingHom k I
  let c (i : Fin 7) := κ (v i)
  have hc : Ideal.span (Set.range c) = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨t,rfl⟩) ((isUnit_iff_ne_zero.mpr ht).map κ)
  let p := Stacks.LinearSystemScheme.coordMor I c hc
  have ov : p ≫ projToSpecCoeff k 6 = 𝟙 _ := by
    rw [projToSpecCoeff,Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap (polyGrading k 6)]
    exact Stacks.LinearSystemScheme.coordMor_comp_projToSpec I c hc
  letI : IsProper (projToSpecCoeff k 6) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 6
  refine ⟨p,ov, (AlgebraicGeometry.isClosed_and_finrank_residueField_of_section
    (projToSpecCoeff k 6) p ov (IsLocalRing.closedPoint k)).1, ?_⟩
  rw [entryIdeal,Scheme.IdealSheafData.support_iSup,Closeds.mem_iInf]
  intro i
  rw [entry_support_iff]
  have eval : Stacks.LinearSystemScheme.evalHom I c = κ.comp (MvPolynomial.eval v) := by
    apply MvPolynomial.ringHom_ext <;> intro a <;>
      simp [Stacks.LinearSystemScheme.evalHom,c,κ,MvPolynomial.eval]
  change IsLocalRing.closedPoint k ∉ p ⁻¹ᵁ Proj.basicOpen (polyGrading k 6) (b i).val
  change IsLocalRing.closedPoint k ∉
    (Proj.fromOfGlobalSections _ (Stacks.LinearSystemScheme.evalHom I c) _) ⁻¹ᵁ _
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ Nat.one_pos (b i).property,
    eval, RingHom.comp_apply, hv, map_zero]
  simp only [Scheme.basicOpen_zero]
  exact not_false

end FanoThreefolds.PanelB.LinearSection
end

section
open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
universe u
namespace FanoThreefolds.PanelB.LinearSection
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem regular_dimensions_equal {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsRegularLocalRing A] [IsRegularLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hf : Function.Surjective f) (hk : RingHom.ker f ≤ maximalIdeal A ^ 2) :
    ringKrullDim A = ringKrullDim B := by
  letI : Algebra A B := f.toAlgebra
  letI : IsLocalHom (algebraMap A B) := inferInstanceAs (IsLocalHom f)
  have e := IsLocalRing.finrank_cotangentSpace_eq_of_ker_le_sq (A := A) (B := B) hf hk
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance,
    ← (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance, e]

/-- The ten entries of *every* Pfaffian matrix defining the full embedded ideal of a smooth
integral threefold in projective six-space span all seven linear coordinates. A vertex over
the original field would preserve all six cotangent dimensions in the quotient stalk. -/
theorem spanning_of_smooth_pfaffian_image {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim X = 3) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6))
    [IsClosedImmersion j] (b : Fin 10 → One k 6) (ideal : j.ker = presentationIdeal b) :
    Submodule.span k (Set.range b) = ⊤ := by
  classical
  by_contra hb
  let P := AlgebraicGeometry.Proj (polyGrading k 6)
  let q := projToSpecCoeff k 6
  letI : IsProper q := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 6
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian q
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 6
  obtain ⟨v,-,hv,hvJ⟩ := exists_closed_vertex b hb
  let y := v (IsLocalRing.closedPoint k)
  let J := entryIdeal b
  have le : j.ker ≤ J^2 := by
    rw [ideal]
    exact pfaffians_le_entry_square b
  have hy : y ∈ j.ker.support := Scheme.IdealSheafData.support_antitone le
    (show y ∈ (J ^ 2).support by rw [Scheme.IdealSheafData.support_pow _ _ (by decide)]; exact hvJ)
  have range : (j.ker.support : Set P) = Set.range j := by
    rw [j.support_ker,j.isClosedEmbedding.isClosed_range.closure_eq]
  obtain ⟨x,hx⟩ := (range ▸ hy : y ∈ Set.range j)
  have hxP : IsClosed ({j x} : Set P) := hx.symm ▸ hv
  have hxX : IsClosed ({x} : Set X) := by
    have e : j ⁻¹' ({j x} : Set P) = {x} := by
      ext y'
      exact j.isClosedEmbedding.injective.eq_iff
    exact e ▸ hxP.preimage j.continuous
  let A := P.presheaf.stalk (j x)
  let B := X.presheaf.stalk x
  letI : IsRegularLocalRing A := Stacks.AlgebraicGeometry.ProjPolyChart.isRegularLocalRing_stalk_proj k 6 (j x)
  letI : IsRegularLocalRing B := isRegularLocalRing_stalk_of_smooth_over_field s x
  have inJ : j x ∈ J.support := hx.symm ▸ hvJ
  have hk : RingHom.ker (j.stalkMap x).hom ≤ maximalIdeal A ^ 2 := by
    rw [← IdealSheafData.stalk_ker_of_isClosedImmersion j x]
    calc IdealSheafData.stalk j.ker (j x) ≤ IdealSheafData.stalk (J ^ 2) (j x) :=
          IdealSheafData.stalk_mono le _
      _ = IdealSheafData.stalk J (j x) ^ 2 := IdealSheafData.stalk_pow J 2 _
      _ ≤ maximalIdeal A ^ 2 := pow_le_pow_left' ((IdealSheafData.stalk_le_maximalIdeal_iff_mem_support
        J (j x)).mpr inJ) 2
  have localEq := regular_dimensions_equal (j.stalkMap x).hom (j.stalkMap_surjective x) hk
  have dP : topologicalKrullDim P = ringKrullDim A :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k P q (j x)).trans
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point q _ hxP)
  have dX : topologicalKrullDim X = ringKrullDim B :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s x).trans
      (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point s _ hxX)
  have dimP : topologicalKrullDim P = 6 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 7) (by decide)
  have impossible : (6 : WithBot ℕ∞) = 3 :=
    dimP.symm.trans (dP.trans (localEq.trans (dX.symm.trans dim)))
  norm_num at impossible

/-- The smooth polarized Pfaffian presentation suffices for the actual over-field linear section.
Spanning is deduced from smoothness and the full scheme-theoretic ideal equality. -/
theorem hasDegreeFivePresentation_of_smoothPfaffians {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (s : X ⟶ Spec (.of k)) [Smooth s]
    (dim : topologicalKrullDim X = 3) (H : X.Modules)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) [IsClosedImmersion j]
    (sj : j ≫ projToSpecCoeff k 6 = s)
    (hj : Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k 6) 1) ≅ H))
    (b : Fin 10 → One k 6) (hker : j.ker = presentationIdeal b) : HasDegreeFivePresentation s H :=
  hasDegreeFivePresentation_of_spanningPfaffians s H j sj hj b
    (spanning_of_smooth_pfaffian_image s dim j b hker) hker

end FanoThreefolds.PanelB.LinearSection
end
