import FanoThreefolds.PanelEAssembly
import FanoThreefolds.PanelGRegularCutTarget
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)
open Stacks.ProjectiveSpace.Cohomology

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Surjectivity of section pullback for a composite implies surjectivity of its first factor
on the pulled-back sheaf. -/
private theorem surjective_first {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (L : Z.Modules)
    (sur : Function.Surjective (pullbackGlobalSections (f ≫ g) L)) :
    Function.Surjective (pullbackGlobalSections f ((Scheme.Modules.pullback g).obj L)) := by
  let e := (Scheme.Modules.pullbackComp f g).app L
  intro y
  obtain ⟨z, hz⟩ := sur (e.hom.app ⊤ y)
  exact ⟨pullbackGlobalSections g L z, Scheme.Modules.hom_app_injective e (op ⊤)
    ((ConcreteCategory.congr_hom (pullbackGlobalSections_comp_hom f g L) z).trans hz)⟩

/-- The construction of a complete system on a proper scheme, retaining
properness even when the line bundle contracts a positive-dimensional fibre. -/
theorem generated_map {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (m : ℕ)
    (count : Module.finrank k (globalSectionsOverField k s A) = m + 1)
    (generated : Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤))) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m), IsProper j ∧ j ≫ projToSpecCoeff k m = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k m) 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1)) := by
  classical
  let S := Spec (.of k)
  letI : Module k Γ(A, ⊤) := Module.compHom _ (baseRingMap s)
  letI := moduleFinite_sections_of_isProper s A
  have rank : Module.finrank k Γ(A, ⊤) = m + 1 := by
    unfold globalSectionsOverField at count
    rw [appLE_top_top_eq_appTop] at count
    exact count
  let b := Module.finBasisOfFinrankEq k Γ(A, ⊤) rank
  have spans (x : Γ(A, ⊤)) :
      x ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin (m + 1)) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span x)
  have gens : Stacks.ProjectiveFromSections.GeneratesStalks (fun i : Fin (m + 1) => b i) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s A _ spans generated
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun i : Fin (m + 1) => b i) gens s
  let M := projectiveSpaceTwistingSheaf m S
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom m S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ gens s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun i : Fin (m + 1) => b i) gens s
  let T := fun i : ULift.{u} (Fin (m + 1)) => projectiveSpaceCoordSection m S i.down
  have pin (i : ULift.{u} (Fin (m + 1))) : e.hom.app ⊤ (pullbackSectionTop φ M (T i)) = b i.down := by
    rw [← pullbackGlobalSections_eq_pullbackSectionTop]
    exact he i.down
  have surφ : Function.Surjective (pullbackGlobalSections φ M) := by
    intro x
    obtain ⟨v,hv⟩ := exists_eq_pullbackSectionTop_of_span s _ φ hφ M e T _ pin spans (e.hom.app ⊤ x)
    exact ⟨v, (pullbackGlobalSections_eq_pullbackSectionTop φ M v).trans
      (Scheme.Modules.hom_app_injective e (op ⊤) hv)⟩
  let P := AlgebraicGeometry.Proj (polyGrading k m)
  let p := projToSpecCoeff k m
  let L : P.Modules := twistingSheaf (polyGrading k m) 1
  let c := (polynomialComparison k m).iso
  let j := φ ≫ c.hom
  let cmp : (Scheme.Modules.pullback c.inv).obj M ≅ L :=
    (Scheme.Modules.pullbackCongr (Stacks.ProjectiveCohomology.polynomialComparison_iso_inv k m)).app _ ≪≫
      Stacks.ProjectiveCohomology.pullbackProjModelIsoHomTwistOverIso k m 1
  have fac : j ≫ c.inv = φ := by simp [j]
  have tri : j ≫ p = s := (Category.assoc _ _ _).trans
    ((congrArg (φ ≫ ·) (Stacks.ProjectiveSpaceChartRatio.polynomialComparison_iso_hom_comp_projToSpecCoeff k m)).trans hφ)
  let pol : (Scheme.Modules.pullback j).obj L ≅ A :=
    (Scheme.Modules.pullback j).mapIso cmp.symm ≪≫ (Scheme.Modules.pullbackComp j c.inv).app _ ≪≫
      (Scheme.Modules.pullbackCongr fac).app _ ≪≫ e
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsProper (j ≫ p) := by rw [tri]; infer_instance
  letI : IsProper j := IsProper.of_comp j p
  refine ⟨j, inferInstance, tri, ⟨pol⟩, ?_⟩
  let r := recognitionRestriction p L j
  have sur : Function.Surjective r := by
    have h := DegreeOneResume.restrictionSurjectiveOfIso j cmp (surjective_first j c.inv M (fac.symm ▸ surφ))
    intro y
    obtain ⟨x,hx⟩ := h y
    exact ⟨x, (pullbackGlobalSections_eq_pullbackSectionTop j L x).symm.trans hx⟩
  have sourceRank : Module.finrank k (globalSectionsOverField k p L) = m + 1 := by
    refine (finrank_globalSectionsOverField k p L).trans
      ((cohomologyOverFieldIsoRestrictScalarsCoeffScalar k m L 0).toLinearEquiv.finrank_eq.trans ?_)
    change Module.finrank k (twistCohomology k m 1 0) = m + 1
    rw [(twistCohomologyIsoHomogeneous k m 1 (by decide)).toLinearEquiv.finrank_eq,
      MvPolynomial.finrank_homogeneousSubmodule, Fintype.card_fin]
    simp
  have targetRank : Module.finrank k (globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) = m + 1 := by
    rw [tri]
    exact (finrank_globalSectionsOverField k s _).trans ((finrank_cohomologyOverField_eq_of_iso k s pol 0).trans
      ((finrank_globalSectionsOverField k s A).symm.trans count))
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k p L) (by omega)
  letI := Module.finite_of_finrank_pos (R := k) (M := globalSectionsOverField k (j ≫ p) ((Scheme.Modules.pullback j).obj L)) (by omega)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := r)
    (sourceRank.trans targetRank.symm)).mpr sur, sur⟩

attribute [local instance] recognitionDivisorInvertible
attribute [local instance] PanelG.RegularCut.cutBaseInvertible PanelG.RegularCut.cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X]

/-- A nonzero pullback cube prevents a dimension drop on the actual
scheme image, irrespective of exceptional fibres. -/
theorem image_dimension (s : X ⟶ Spec (.of k)) [IsProper s] (dx : topologicalKrullDim X = 3)
    (q : Y ⟶ Spec (.of k)) [IsProper q] (j : X ⟶ Y) [IsProper j] (tri : j ≫ q = s)
    (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (nz : selfIntersectionNumber k s (𝟙 X) 3 dx.le ((Scheme.Modules.pullback j).obj L) ≠ 0) :
    topologicalKrullDim j.image = 3 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  letI : IsNoetherian X := {}
  have eq : topologicalKrullDim j.image = topologicalKrullDim (Set.range j.imageι) :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Topology.IsEmbedding.toHomeomorph j.imageι.isEmbedding).isHomeomorph
  have upper : topologicalKrullDim j.image ≤ 3 := by
    rw [eq,range_imageι_eq_closure_range]
    exact (topologicalKrullDim_closure_range_le k j s q tri).trans_eq dx
  refine upper.eq_or_lt.resolve_right fun h => nz ?_
  have small : topologicalKrullDim (𝟙 X ≫ j).image < (3 : WithBot ℕ∞) := by
    rw [Category.id_comp]
    exact h
  exact intersectionNumber_pullback_eq_zero k s q j tri (𝟙 X) 3 dx.le (fun _ => L) small

/-- The degree formula for a generated polarization on a proper integral
threefold with nonzero cube, using the full scheme-theoretic image. -/
theorem map_degree (s : X ⟶ Spec (.of k)) [IsProper s] (dx : topologicalKrullDim X = 3)
    (M : X.Modules) [Stacks.Ample.IsInvertibleModule X M]
    {d : ℤ} (vol : selfIntersectionNumber k s (𝟙 X) 3 dx.le M = d) (nz : d ≠ 0)
    {m : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) [IsProper j]
    (tri : j ≫ projToSpecCoeff k m = s)
    (pol : PanelG.RegularCut.cutTwist j 1 ≅ M)
    [IsIntegral j.image] [IsDominant j.toImage] [LocallyOfFiniteType j.toImage] :
    ∃ dy : topologicalKrullDim j.image = 3, (degreeOver j.toImage : ℤ) *
      selfIntersectionNumber k (j.imageι ≫ projToSpecCoeff k m) (𝟙 _) 3 dy.le
        (PanelG.RegularCut.cutTwist j.imageι 1) = d := by
  let q := projToSpecCoeff k m
  let L : (AlgebraicGeometry.Proj (polyGrading k m)).Modules := twistingSheaf (polyGrading k m) 1
  let T : j.image.Modules := PanelG.RegularCut.cutTwist j.imageι 1
  letI : Stacks.Ample.IsInvertibleModule (AlgebraicGeometry.Proj (polyGrading k m)) L :=
    PanelG.RegularCut.cutBaseInvertible k m 1
  letI : Stacks.Ample.IsInvertibleModule j.image T := PanelG.RegularCut.cutTwistInvertible j.imageι 1
  letI := isInvertible_pullbackObj j L
  have val : selfIntersectionNumber k s (𝟙 X) 3 dx.le ((Scheme.Modules.pullback j).obj L) = d :=
    (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le
      (fun _ => (Scheme.Modules.pullback j).obj L) (fun _ => M) (fun _ => ⟨pol⟩)).trans vol
  have dy := image_dimension s dx q j tri L (val.trans_ne nz)
  have fac : j.toImage ≫ j.imageι ≫ q = s :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) j.toImage_imageι).trans tri)
  let e : (Scheme.Modules.pullback j.toImage).obj T ≅ (Scheme.Modules.pullback j).obj L :=
    (Scheme.Modules.pullbackComp _ _).app L ≪≫
      (Scheme.Modules.pullbackCongr j.toImage_imageι).app L
  letI := isInvertible_pullbackObj j.toImage T
  letI : IsClosedImmersion j.imageι := IsClosedImmersion.instSubschemeι _
  have product := selfIntersectionNumber_pullback_of_isDominant k s (j.imageι ≫ q) j.toImage
    fac 3 dx dy T
  exact ⟨dy,product.symm.trans ((intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dx.le
    (fun _ => (Scheme.Modules.pullback j.toImage).obj T) (fun _ => (Scheme.Modules.pullback j).obj L)
    (fun _ => ⟨e⟩)).trans val)⟩

end FanoThreefolds.PanelE.GenusBound.Point
