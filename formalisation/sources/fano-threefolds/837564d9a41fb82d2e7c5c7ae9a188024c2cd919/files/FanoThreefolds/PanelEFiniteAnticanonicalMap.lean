import FanoThreefolds.PanelEFailedTestChart
import FanoThreefolds.PanelEMarkedProjection
import FanoThreefolds.PanelEProjectedCutPolarization
import FanoThreefolds.PanelEProjectedSystems
import StacksFrontier.AlgebraicGeometry.Variety.ImageDimension
import FanoThreefolds.PanelEGeneralAnticanonicalTarget
import FanoThreefolds.PanelEAssembly
import FanoThreefolds.DoubleSolidGenerationDegree
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.IsomorphismInvariance
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoClassification

section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges (twistOne formSection systemSection)

universe u
namespace FanoThreefolds.PanelE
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

set_option maxHeartbeats 1200000 in
/-- A finite degree-one anticanonical map onto its nondegenerate image of
ambient dimension greater than three separates every original length-two
subscheme. The marked subsystem is taken from actual linear forms through
the image of the proposed test. -/
theorem markedFiniteDegreeOne_separates
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProjectiveVariety k (X ↘ Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral Y] (dimension : topologicalKrullDim X = 3)
    (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (anti : H ≅ sheafDual (canonicalBundle (X ↘ Spec (.of k)))) (amp : Scheme.Modules.IsAmple X H)
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (degree : degreeOver f = 1)
    {m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsClosedImmersion i]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k (m+1)) 1)))
    (more : 3 < m+1) (o : Y.Opens) (dense : Dense (o : Set Y)) (iso : IsIso (f ∣_ o))
    (tr : (f ≫ i) ≫ projToSpecCoeff k (m+1) = X ↘ Spec (.of k))
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (twistingSheaf (polyGrading k (m+1)) 1) ≅ H)
    {T : Scheme.{u}} (r : T ⟶ X) [IsClosedImmersion r]
    (length : IsZeroDimensionalOfDegree (r ≫ X ↘ Spec (.of k)) 2) :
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
  letI : Smooth (f ≫ i ≫ projToSpecCoeff k (m+1)) := tr'.symm ▸ inferInstanceAs (Smooth sX)
  obtain ⟨p,j,overk,hj,hy,b₀,fac⟩ := failedPolarizedTest_imagePointChart sX H f i tr pol r length fails
  let y := i (p (IsLocalRing.closedPoint k))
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
    exact projected_point_closed_in_finite_fiber h y hy x (not_not.mp hx)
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
  have lower := centeredSystem_imageDimension_ge_source (n := 3) i nd f degree dimension more
    g overU p overk j hj G e
  change ∀ free' : ⨆ a : Fin (m+1) → k, nonvanishingOpen U.toScheme G (systemSection b' a) = ⊤,
    topologicalKrullDim X ≤ topologicalKrullDim (closure (Set.range
      (morphismOfGeneratingSections k (Fin (m+1) → k) G (systemSection b') free'))) at lower
  rw [same] at lower
  have dU : topologicalKrullDim U.toScheme = 3 :=
    (topologicalKrullDim_eq_of_isOpen k X sX (U : Set X) U.isOpen ⟨_,genericIn⟩).symm.trans dimension
  have eq := le_antisymm ((marked_projected_dimension_upper G b free).trans dU.le)
    (dimension.ge.trans (lower free))
  exact fails (anticanonical_separates_of_projected_dimension dimension H anti amp f i o iso
    tr pol r length s van U outside meets free eq)

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite map of function-field degree one has an isomorphism locus containing
a dense open of its integral target, even when the target is singular. -/
theorem finiteDegreeOne_dense_iso_open {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (degree : degreeOver f = 1) :
    ∃ U : Y.Opens, Dense (U : Set Y) ∧ IsIso (f ∣_ U) := by
  classical
  letI : Surjective f := surjective_of_isIntegralHom_of_isDominant f
  letI := (dominantFunctionFieldMap f).toAlgebra
  have bij : Function.Bijective (dominantFunctionFieldMap f) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (show Module.finrank Y.functionField X.functionField = 1 from degree)
  have undo {y z : Y} (e : y = z)
      (a : Y.presheaf.stalk y ⟶ X.presheaf.stalk (genericPoint X))
      (h : Function.Bijective (e ▸ a : Y.presheaf.stalk z ⟶ X.presheaf.stalk (genericPoint X)).hom) :
      Function.Bijective a.hom := by cases e; exact h
  have eqp : f (genericPoint X) = genericPoint Y := genericPoint_eq_of_surjective f
  letI : IsIso (f.stalkMap (genericPoint X)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (undo eqp _ bij)
  letI : Finite (irreducibleComponents X) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  letI : Finite (irreducibleComponents Y) := by rw [irreducibleComponents_eq_singleton]; infer_instance
  exact exists_dense_open_isIso_morphismRestrict_of_isBirational f
    (isBirational_of_isIso_stalkMap_genericPoint f) (Or.inl inferInstance)
    (Or.inl ⟨inferInstance,inferInstance⟩)

/-- Separation of all original degree-two schemes makes the supplied complete
map a closed immersion, with its given target and polarization. -/
theorem completeMap_closed_of_degreeTwo_separation
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (q : Y ⟶ Spec (.of k)) [IsSeparated q]
    (j : X ⟶ Y) (triangle : j ≫ q = s) (L : Y.Modules) (A : X.Modules)
    [Stacks.Ample.IsInvertibleModule X A] (pol : (Scheme.Modules.pullback j).obj L ≅ A)
    (onto : Function.Surjective (pullbackSectionTop j L)) (sep : SurjectsOnDegreeTwo s A) :
    IsClosedImmersion j := by
  let ψ := fun x : Γ(L, ⊤) => pol.hom.app ⊤ (pullbackSectionTop j L x)
  apply isClosedImmersion_of_surjectsOnDegreeTwo j s q triangle pol
    (t := id) (ψ := ψ) (fun _ => rfl) _ sep
  intro a
  obtain ⟨x,hx⟩ := onto (pol.inv.app ⊤ a)
  exact ⟨x,(congrArg (pol.hom.app ⊤) hx).trans (Scheme.Modules.app_inv_app pol.symm ⊤ a)⟩

private theorem ambientSections_injective_on_image {X Y P : Scheme.{u}}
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

set_option maxHeartbeats 800000 in
/-- Four anticanonical sections give cube two. A finite polarized map to polynomial
projective three-space has the entire space as its image and has degree two. -/
theorem fourSection_image_degree {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    [IsIntegral X] [IsIntegral Y] (dim : topologicalKrullDim X = 3)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (anti : A ≅ sheafDual (canonicalBundle s)) (amp : Scheme.Modules.IsAmple X A)
    (four : Module.finrank k (globalSectionsOverField k s A) = 4)
    (f : X ⟶ Y) [IsFinite f] [IsDominant f]
    (i : Y ⟶ DoubleSolidBase k) [IsClosedImmersion i]
    (triangle : (f ≫ i) ≫ projToSpecCoeff k 3 = s)
    (pol : (Scheme.Modules.pullback (f ≫ i)).obj (doubleSolidTwist k 1) ≅ A) :
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 ∧ IsIso i ∧ degreeOver f = 2 := by
  let P := DoubleSolidBase k
  let q := projToSpecCoeff k 3
  let T := doubleSolidTwist k 1
  letI : IsProper q := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 3
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 3
  letI : Stacks.Ample.IsInvertibleModule P T := doubleSolidTwistInvertible k 1
  letI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback (f ≫ i)).obj T) :=
    isInvertible_pullbackObj (f ≫ i) T
  have dP : topologicalKrullDim P = 3 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 4) (by decide)
  have vol := anticanonicalVolume_eq_twice_sections_sub_six s dim A anti amp
  rw [four] at vol
  norm_num at vol
  have cube := (intersectionNumber_eq_of_forall_iso k s (𝟙 X) 3 dim.le
    (fun _ => (Scheme.Modules.pullback (f ≫ i)).obj T) (fun _ => A) (fun _ => ⟨pol⟩)).trans vol
  letI : IsDominant (f ≫ i) := by
    by_contra notDominant
    have zero := selfIntersectionNumber_pullback_eq_zero_of_not_isDominant k s q (f ≫ i)
      triangle 3 notDominant (by decide) dim.le dP T
    exact (by decide : (2 : ℤ) ≠ 0) (cube.symm.trans zero)
  letI : Surjective (f ≫ i) := surjective_of_isIntegralHom_of_isDominant _
  letI : Surjective i := ⟨fun y => by
    obtain ⟨x,hx⟩ := (f ≫ i).surjective y
    exact ⟨f x,hx⟩⟩
  letI : IsIso i := isIso_of_isClosedImmersion_of_surjective i
  let L := (Scheme.Modules.pullback i).obj T
  letI : Stacks.Ample.IsInvertibleModule Y L := isInvertible_pullbackObj i T
  have dY : topologicalKrullDim Y = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ i.homeomorph.isHomeomorph).trans dP
  have tY : f ≫ (i ≫ q) = s := (Category.assoc f i q).symm.trans triangle
  have prod := anticanonicalImage_degree_product s dim (i ≫ q) dY f tY L A
    ((Scheme.Modules.pullbackComp f i).app T ≪≫ pol) anti amp
  have cubeY : selfIntersectionNumber k (i ≫ q) (𝟙 Y) 3 dY.le L = 1 :=
    (intersectionNumber_pullback_of_isIso k (i ≫ q) q i rfl 3 dY dP.le (fun _ => T)).trans
      (doubleSolidBase_hyperplaneCube k dP)
  rw [cubeY,four,mul_one] at prod
  exact ⟨vol,inferInstance,by omega⟩

set_option maxHeartbeats 1000000 in
/-- For this supplied threefold, generation of its anticanonical stalks gives a
finite complete map that either embeds it or has degree two onto its scheme image. -/
theorem anticanonicalMap_of_generatesStalks {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI invA : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let a := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 invA
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ B : X.picardGroup, X.picardClass A a = n • B} 1 →
    Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A, ⊤) → Γ(A, ⊤)) →
    ∃ (m : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)),
      Module.finrank k (globalSectionsOverField k s A) = m + 1 ∧ IsFinite j ∧
      j ≫ projToSpecCoeff k m = s ∧
      Nonempty ((Scheme.Modules.pullback j).obj (twistingSheaf (polyGrading k m) 1) ≅ A) ∧
      Function.Bijective (pullbackSectionTop j (twistingSheaf (polyGrading k m) 1)) ∧
      (IsClosedImmersion j ∨
        ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (p : X ⟶ j.ker.subscheme)
          (_ : IsFinite p) (_ : IsDominant p), p ≫ j.ker.subschemeι = j ∧
            Function.Surjective p ∧ degreeOver p = 2) := by
  classical
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho index generated => ?_
  letI : X.Over (Spec (.of k)) := ⟨s⟩
  letI : IsProjectiveVariety k (X ↘ Spec (.of k)) := inferInstanceAs (IsProjectiveVariety k s)
  letI : Smooth (X ↘ Spec (.of k)) := inferInstanceAs (Smooth s)
  obtain ⟨m,j,count,finite,tri,⟨pol⟩,complete,intX,intY,f,hf,hd,fac,sur,deg⟩ :=
    anticanonicalImageDegreeOfGenerationStatement_proved k X s dim ample rho index generated
  change Module.finrank k (globalSectionsOverField k s A) = m+1 at count
  refine ⟨m,j,count,finite,tri,⟨pol⟩,complete,?_⟩
  letI : IsIntegral X := intX
  letI : IsIntegral j.ker.subscheme := intY
  letI : IsFinite f := hf
  letI : IsDominant f := hd
  rcases deg with one | two
  · obtain ⟨_,_,_,g,g2,_,rank⟩ := genusNumericsStatement_proved k X s dim ample rho index
    change (Module.finrank k (globalSectionsOverField k s A) : ℤ) = g+2 at rank
    have lower : 3 ≤ m := by omega
    let i := j.ker.subschemeι
    letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
    let L := twistingSheaf (polyGrading k m) 1
    have triangle : (f ≫ i) ≫ projToSpecCoeff k m = s := by rw [fac,tri]
    let e : (Scheme.Modules.pullback (f ≫ i)).obj L ≅ A :=
      (Scheme.Modules.pullbackCongr fac).app L ≪≫ pol
    by_cases three : m = 3
    · subst m
      obtain ⟨_,_,two⟩ := fourSection_image_degree s dim A (Iso.refl _) ample count f i triangle e
      exact Or.inr ⟨intX,intY,f,hf,hd,fac,sur,two⟩
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      have more : 3 < n+1 := by omega
      have inj : Function.Injective (pullbackSectionTop (f ≫ i) L) := by rw [fac]; exact complete.1
      have nd := ambientSections_injective_on_image f i L inj
      obtain ⟨U,dense,good⟩ := finiteDegreeOne_dense_iso_open f one
      have separates : SurjectsOnDegreeTwo s A := by
        intro Z r hr length
        letI : IsClosedImmersion r := hr
        exact markedFiniteDegreeOne_separates dim A (Iso.refl _) ample f one i nd more U dense
          good triangle e r length
      letI : IsProper (projToSpecCoeff k (n+1)) :=
        Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k (n+1)
      exact Or.inl (completeMap_closed_of_degreeTwo_separation s _ j tri L A pol complete.2 separates)
  · exact Or.inr ⟨intX,intY,f,hf,hd,fac,sur,two⟩

/-- The pointwise map theorem gives the stated universal implication. -/
theorem anticanonicalMap_of_globalGeneration
    (generated : AnticanonicalGlobalGenerationStatement.{u}) : AnticanonicalMapStatement.{u} :=
  fun k _ _ _ X s _ _ dim amp rho idx => anticanonicalMap_of_generatesStalks s dim amp rho idx (generated k X s dim amp rho idx)

end FanoThreefolds.PanelE
end
