import FanoThreefolds.NativeGenusBoundLocalProjection
import FanoThreefolds.NativeGenusBoundPairSeparation
import FanoThreefolds.PanelEFiniteAnticanonicalMap

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (twistOne formSection systemSection)

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point
attribute [local instance] MvPolynomial.gradedAlgebra globalSectionsModule recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem marked_generic_not_closed {X : Scheme.{u}} [IsIntegral X]
    (dim : topologicalKrullDim X = 3) : ¬ IsClosed ({genericPoint X} : Set X) := by
  intro cl
  have all (x : X) : x = genericPoint X := (genericPoint_specializes x).mem_closed cl (by simp)
  letI : Subsingleton X := ⟨fun a b => (all a).trans (all b).symm⟩
  have zero : topologicalKrullDim X = 0 := topologicalKrullDim_eq_zero_of_subsingleton
  exact (by decide : (3 : WithBot ℕ∞) ≠ 0) (dim.symm.trans zero)

set_option maxHeartbeats 800000 in
private theorem marked_projected_dimension_upper {k : Type u} [Field k]
    {T : Scheme.{u}} [T.Over (Spec (.of k))] [LocallyOfFiniteType (T ↘ Spec (.of k))]
    [NoetherianSpace T] {m : ℕ} (G : T.Modules) [Stacks.Ample.IsInvertibleModule T G]
    (v : Fin (m+1) → Γ(G,⊤))
    (free : ⨆ a : Fin (m+1) → k, nonvanishingOpen T G (systemSection v a) = ⊤) :
    topologicalKrullDim (closure (Set.range
      (morphismOfGeneratingSections k (Fin (m+1) → k) G (systemSection v) free))) ≤
        topologicalKrullDim T := by
  let b := Pi.basisFun k (Fin (m+1))
  let h := projectedGeneratedMap b G (systemSection v) free
  letI : IsProper (projToSpecCoeff k m) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k m
  have tr : h ≫ projToSpecCoeff k m = T ↘ Spec (.of k) := by
    rw [Stacks.ProjectiveCohomology.projToSpecCoeff_eq_projModelToSpec]
    exact projectedGeneratedMap_over b G (systemSection v) free
  exact (projectedGeneratedMap_imageDimension b G (systemSection v) free).ge.trans
    (topologicalKrullDim_closure_range_le k h (T ↘ Spec (.of k)) (projToSpecCoeff k m) tr)

private theorem image_sections_injective {X Y P : Scheme.{u}}
    (f : X ⟶ Y) (i : Y ⟶ P) (L : P.Modules)
    (complete : Function.Injective (pullbackSectionTop (f ≫ i) L)) :
    Function.Injective (pullbackSectionTop i L) := by
  intro a b h
  apply complete
  let e := (Scheme.Modules.pullbackComp f i).app L
  exact Scheme.Modules.inv_app_injective e (op ⊤)
    ((pullbackSectionTop_comp f i L a).trans
      ((congrArg (pullbackSectionTop f ((Scheme.Modules.pullback i).obj L)) h).trans
        (pullbackSectionTop_comp f i L b).symm))

set_option maxHeartbeats 1200000 in
/-- Separation of an actual length-two test for a proper anticanonical map.
One point of its support suffices, provided the fibre over its image consists
of closed points and the finite birational model is regular there. -/
theorem local_separation
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProjectiveVariety k (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral Y] (dimension : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (X ↘ Spec (.of k)))) {l : ℕ}
    (vol : selfIntersectionNumber k (X ↘ Spec (.of k)) (𝟙 X) 3 dimension.le H = 2 * (l : ℤ))
    (rank : l + 3 ≤ Module.finrank k (globalSectionsOverField k (X ↘ Spec (.of k)) H))
    (f : X ⟶ Y) [IsProper f] [IsDominant f]
    {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsClosedImmersion i]
    (complete : Function.Injective (pullbackSectionTop (f ≫ i) (twistingSheaf (polyGrading k (m+1)) 1)))
    [IsIntegral Z] [IsNormal Z] (ν : Z ⟶ Y) [IsFinite ν] [IsDominant ν]
    [LocallyOfFiniteType (ν ≫ i ≫ projToSpecCoeff k (m+1))]
    (degree : degreeOver ν = 1) (dz : topologicalKrullDim Z = 3)
    (more : 3 < m+1) (o : Y.Opens) (dense : Dense (o : Set Y)) (iso : IsIso (f ∣_ o))
    (tr : (f ≫ i) ≫ projToSpecCoeff k (m+1) = X ↘ Spec (.of k))
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k (m+1)) 1) ≅ H)
    {T : Scheme.{u}} (r : T ⟶ X) [IsClosedImmersion r]
    (length : IsZeroDimensionalOfDegree (r ≫ X ↘ Spec (.of k)) 2)
    (t : T) (finite : ∀ x : X, f x = f (r t) → IsClosed ({x} : Set X))
    (regular : ∀ z : Z, ν z = f (r t) → IsRegularLocalRing (Z.presheaf.stalk z)) :
    Function.Surjective (pullbackSectionTop r H) := by
  classical
  by_contra fails
  let sX := X ↘ Spec (.of k)
  let P := AlgebraicGeometry.Proj (polyGrading k (m+1))
  let L := twistOne k (m+1)
  let h := f ≫ i
  let M := (Scheme.Modules.pullback h).obj L
  letI : Stacks.Ample.IsInvertibleModule X M := isInvertible_pullbackObj h L
  letI : IsIntegral X := (inferInstance : IsProjectiveVariety k sX).toIsVariety.toIsIntegral
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  letI : IsNoetherian X := {}
  have tr' : f ≫ i ≫ projToSpecCoeff k (m+1) = sX := (Category.assoc _ _ _).symm.trans tr
  have nd := image_sections_injective f i L complete
  obtain ⟨p,j,overk,hj,hy,b₀,fac⟩ := failedPolarizedTest_imagePointChart sX H f i tr pol r length fails
  let y := i (p (IsLocalRing.closedPoint k))
  have atPoint : f (r t) = p (IsLocalRing.closedPoint k) := by
    apply i.isClosedEmbedding.injective
    exact (congrArg (fun h : T ⟶ P => h t) fac).trans (P.fromSpecResidueField_apply y (b₀ t))
  have pre : i ⁻¹' ({y} : Set P) = {p (IsLocalRing.closedPoint k)} := by
    ext z
    change i z = i (p (IsLocalRing.closedPoint k)) ↔ z = p (IsLocalRing.closedPoint k)
    exact i.isClosedEmbedding.injective.eq_iff
  have cl : IsClosed ({p (IsLocalRing.closedPoint k)} : Set Y) := pre ▸ hy.preimage i.continuous
  have reg (z : Z) (hz : ν z = p (IsLocalRing.closedPoint k)) : IsRegularLocalRing (Z.presheaf.stalk z) :=
    regular z (hz.trans atPoint.symm)
  let c := imageCoordinateValues i j p hj
  let v := centeredHyperplaneSections h j c
  let s := fun a : Fin (m+1) => pol.hom.app ⊤ (v a)
  let U : X.Opens := h ⁻¹ᵁ ⟨({y} : Set P)ᶜ,hy.isOpen_compl⟩
  let G := (Scheme.Modules.pullback U.ι).obj H
  letI : Stacks.Ample.IsInvertibleModule U.toScheme G := isInvertible_pullbackObj _ _
  let b := fun a : Fin (m+1) => pullbackGlobalSections U.ι H (s a)
  have marked := centeredHyperplanes_fibre i h p overk j hj
  have van (a : Fin (m+1)) : pullbackGlobalSections r H (s a) = 0 := by
    have z : pullbackGlobalSections r M (v a) = 0 := marked.2.2 r b₀ fac a
    let E : M ≅ H := pol
    let Tmap := ((Scheme.Modules.pullback r).map E.hom).app ⊤
    exact (Stacks.AlgebraicGeometry.IdealOfClosedSubscheme.pullbackGlobalSections_naturality
      r (F := M) (G := H) E.hom (v a)).trans
        ((congrArg (fun t : Γ((Scheme.Modules.pullback r).obj M,⊤) => Tmap t) z).trans (map_zero Tmap.hom))
  have outside (x : X) (hx : x ∉ U) : IsClosed ({x} : Set X) := by
    change ¬ h x ≠ y at hx
    apply finite
    exact (i.isClosedEmbedding.injective (show i (f x) = i (p (IsLocalRing.closedPoint k)) from
      not_not.mp hx)).trans atPoint.symm
  have genericIn : genericPoint X ∈ U := by
    by_contra hx
    exact marked_generic_not_closed dimension (outside _ hx)
  letI : Nonempty U.toScheme := ⟨⟨_,genericIn⟩⟩
  letI : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  letI : IsDominant U.ι := ⟨U.ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ sX⟩
  letI : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (U.ι ≫ sX))
  letI : NoetherianSpace U.toScheme := inferInstanceAs (NoetherianSpace U)
  have meets : ∃ z : U.toScheme, f (U.ι z) ∈ o := by
    refine ⟨⟨genericPoint X,genericIn⟩,?_⟩
    have crit : IsDominant f ↔ f (genericPoint X) = genericPoint Y :=
      (tfae_isDominant_of_isIntegral f).out 1 2 rfl rfl
    have eq : f (genericPoint X) = genericPoint Y := crit.mp inferInstance
    exact eq.symm ▸ (genericPoint_specializes dense.nonempty.choose).mem_open o.isOpen
      dense.nonempty.choose_spec
  have free : ⨆ a : Fin (m+1) → k, nonvanishingOpen U.toScheme G (systemSection b a) = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨a,ha⟩ := (marked.1 (U.ι x)).2 (show h (U.ι x) ≠ y from x.2)
    apply Opens.mem_iSup.mpr
    refine ⟨Pi.single a 1,?_⟩
    have ev : systemSection (k := k) (L := G) b (Pi.single a 1) = b a :=
      (Fintype.linearCombination_apply_single k b a (1 : k)).trans (one_smul k (b a))
    have overX : U.ι x ∈ Stacks.Ample.nonvanishingLocus H (s a) :=
      (Stacks.Ample.nonvanishingLocus_congr (show M ≅ H from pol) (v a)).symm.subset ha
    have overU : x ∈ nonvanishingOpen U.toScheme G (b a) :=
      (Iff.of_eq (congrArg (fun V : U.toScheme.Opens => x ∈ V)
        (Stacks.AlgebraicGeometry.GeneratingSectionsRestrict.nonvanishingOpen_pullbackGlobalSections
          U.ι H (s a)))).mpr overX
    exact (Iff.of_eq (congrArg (fun t : Γ(G,⊤) => x ∈ nonvanishingOpen U.toScheme G t) ev)).mpr overU
  let g := U.ι ≫ f
  obtain ⟨e,he⟩ := projected_restricted_polarization_sections U.ι f i L H pol
  let b' := fun a : Fin (m+1) => e.hom.app ⊤ (centeredHyperplaneSections (g ≫ i) j c a)
  have same : b' = b := funext fun a => he (formSection (centeredHyperplane j c a))
  have overU : g ≫ i ≫ projToSpecCoeff k (m+1) = U.toScheme ↘ Spec (.of k) :=
    (Category.assoc U.ι f _).trans (congrArg (U.ι ≫ ·) tr')
  have lower := centered_dimension_of_regular_fibre (n := 3) i nd ν degree dz more
    g overU p overk cl reg j hj G e
  change ∀ free' : ⨆ a : Fin (m+1) → k, nonvanishingOpen U.toScheme G (systemSection b' a) = ⊤,
    topologicalKrullDim Z ≤ topologicalKrullDim (closure (Set.range
      (morphismOfGeneratingSections k (Fin (m+1) → k) G (systemSection b') free'))) at lower
  rw [same] at lower
  have dU : topologicalKrullDim U.toScheme = 3 :=
    (topologicalKrullDim_eq_of_isOpen k X sX (U : Set X) U.isOpen ⟨_,genericIn⟩).symm.trans dimension
  have eq := le_antisymm ((marked_projected_dimension_upper G b free).trans dU.le)
    (dz.ge.trans (lower free))
  exact fails (proper_separates_of_projected_dimension dimension H anti vol rank f i o iso
    tr pol r length s van U outside meets free eq)

end FanoThreefolds.PanelE.GenusBound.Point
