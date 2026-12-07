import FanoThreefolds.PanelEPointResiduals
import StacksFrontier.AlgebraicGeometry.Morphisms.UnitPushforwardFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.ProperFlatFamily.UniversalDirectImage
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.GlobalFunctions
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.BaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.CanonicalSheaf
import StacksFrontier.AlgebraicGeometry.DeRham.Complex.BaseChange
import StacksFrontier.AlgebraicGeometry.Picard.ClosedPointDegreeOne
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Dimension
import FanoThreefolds.PanelEPointFiniteBase
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections
import MMP.AlgebraicGeometry.Divisor.InvertibleSheafCartier
import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
import StacksFrontier.AlgebraicGeometry.RelativeVeryAmple.TensorPower
import StacksFrontier.Topology.Sheaves.Cohomology.Locality.CohomologyVanishesLocally

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the actual product with the polynomial projective line, the first projection
induces an isomorphism from the structure sheaf to its direct image. -/
theorem residualProduct_isIso_c {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) : IsIso (pullback.fst s (projToSpecCoeff k 1)).c := by
  let p := projToSpecCoeff k 1
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  have h : Function.Bijective p.appTop :=
    (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.bijective_inv_comp_iff
      (Scheme.ΓSpecIso (.of k)) p.appTop).mp
      (Stacks.ProjectiveSpace.Cohomology.bijective_coeffToGlobalSections k 1)
  have hp : IsIso p.c :=
    (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_bijective_appTop p).2 h
  apply (Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit
    (pullback.fst s p)).2
  exact Scheme.Hom.isIso_unitToPushforwardObjUnit_of_isPullback p
    (IsPullback.of_hasPullback s p).flip
    ((Stacks.AlgebraicGeometry.ProperFlatFamilyUnit.isIso_c_iff_isIso_unitToPushforwardObjUnit p).1 hp)

/-- Every section of the pulled-back invertible sheaf is the pullback of a unique original section. -/
theorem residualProduct_sections_bijective {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    Function.Bijective (pullbackGlobalSections (pullback.fst s (projToSpecCoeff k 1)) A) := by
  let pr := pullback.fst s (projToSpecCoeff k 1)
  letI : IsIso pr.c := residualProduct_isIso_c s
  have comparison : (fun a : Γ(A, ⊤) => pullbackGlobalSections pr A a) = pullbackSectionTop pr A :=
    funext (pullbackGlobalSections_eq_pullbackSectionTop pr A)
  change Function.Bijective (fun a : Γ(A, ⊤) => pullbackGlobalSections pr A a)
  rw [comparison]
  exact Scheme.Modules.bijective_pullbackGlobalSection_of_isIso_c pr A

/-- Scheme-theoretic equality for the base ideal formed using all global sections. -/
theorem residualProduct_completeBaseIdeal {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    let pr := pullback.fst s (projToSpecCoeff k 1)
    letI := isInvertible_pullbackObj pr A
    fixedCompleteBaseIdeal ((Scheme.Modules.pullback pr).obj A) =
      (fixedCompleteBaseIdeal A).comap pr := by
  let pr := pullback.fst s (projToSpecCoeff k 1)
  letI : IsIso pr.c := residualProduct_isIso_c s
  exact fixedCompleteBaseIdeal_pullback_eq pr A

/-- If every original section vanishes twice at a closed point, the complete
system on the product vanishes on the doubled scheme-theoretic inverse image. -/
theorem residualProduct_double_point {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (x : X) (closed : IsClosed ({x} : Set X))
    (twice : ∀ a : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A a) x ≤
      IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2) :
    let pr := pullback.fst s (projToSpecCoeff k 1)
    let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    letI := isInvertible_pullbackObj pr A
    fixedCompleteBaseIdeal ((Scheme.Modules.pullback pr).obj A) ≤ (P.comap pr) ^ 2 := by
  intro pr P
  letI := isInvertible_pullbackObj pr A
  letI : IsIso pr.c := residualProduct_isIso_c s
  have h : fixedCompleteBaseIdeal A ≤ P ^ 2 :=
    iSup_le fun a => (le_pointIdealSquare_iff_stalk (zeroScheme X A a) closed).2 (twice a)
  rw [fixedCompleteBaseIdeal_pullback_eq pr A, ← Stacks.IdealSheaf.comap_pow]
  exact Scheme.IdealSheafData.comap_mono pr h

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

@[instance_reducible] private noncomputable local instance residualProductCanonicalTensor
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.property

/-- Fourth relative differentials of the product of a smooth threefold with the
polynomial projective line over its original field. Both factors are pulled back
as sheaves by the two projections of the scheme fibre product. -/
theorem residualProduct_canonical {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let p := projToSpecCoeff k 1
    let f := pullback.fst s p
    let g := pullback.snd s p
    Nonempty (Scheme.Hom.relativeDifferentialForms (f ≫ s) 4 ≅
      Stacks.SheafOfModules.schemeTensor (pullback s p)
        ((Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentialForms s 3))
        ((Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 1) (-2)))) := by
  intro p f g
  let W := pullback s p
  let M := (Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentials s)
  let N := (Scheme.Modules.pullback g).obj (Scheme.Hom.relativeDifferentials p)
  let sq : IsPullback f g s p := IsPullback.of_hasPullback s p
  let a := Scheme.Hom.relativeDifferentialsMap f s (f ≫ s) (𝟙 _) (Category.comp_id (f ≫ s)).symm
  let b := Scheme.Hom.relativeDifferentialsMap g p (f ≫ s) (𝟙 _)
    (sq.w.symm.trans (Category.comp_id (f ≫ s)).symm)
  letI : IsIso (biprod.desc a b) := Scheme.Hom.isIso_biprodDesc_relativeDifferentialsMap f g s p sq
  let e : M ⊞ N ≅ Scheme.Hom.relativeDifferentials (f ≫ s) := asIso (biprod.desc a b)
  letI : MMP.Mori.IsVariety k s := inferInstanceAs (AlgebraicGeometry.IsVariety k s)
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : SmoothOfRelativeDimension 1 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 1
  letI := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials s 3
  letI := Stacks.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials p 1
  let rm : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} M 3 :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback f (Scheme.Hom.relativeDifferentials s) 3
  let rn : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} N 1 :=
    AlgebraicGeometry.isFiniteLocallyFreeOfRank_pullback g (Scheme.Hom.relativeDifferentials p) 1
  let det := Scheme.Modules.exteriorPowerTensorExteriorPowerIso
    (biprod.inl : M ⟶ M ⊞ N) (biprod.snd : M ⊞ N ⟶ N) (by simp)
    (ShortComplex.Splitting.ofHasBinaryBiproduct M N).shortExact 3 0 (hE' := rm) (hE'' := rn)
  let l : Scheme.Modules.exteriorPower M 3 ≅
      (Scheme.Modules.pullback f).obj (Scheme.Hom.relativeDifferentialForms s 3) :=
    (Scheme.Modules.exteriorPowerPullbackIso f (Scheme.Hom.relativeDifferentials s) 3).symm
  let r : Scheme.Modules.exteriorPower N 1 ≅
      (Scheme.Modules.pullback g).obj (twistingSheaf (polyGrading k 1) (-2)) :=
    (Scheme.Modules.exteriorPowerPullbackIso g (Scheme.Hom.relativeDifferentials p) 1).symm ≪≫
      (Scheme.Modules.pullback g).mapIso
        (Stacks.AlgebraicGeometry.ProjEulerSequence.exteriorPowerRelativeDifferentialsIso k 1)
  exact ⟨(Scheme.Modules.exteriorPowerFunctor W 4).mapIso e.symm ≪≫ det.symm ≪≫
    whiskerRightIso l _ ≪≫ whiskerLeftIso _ r⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- On the inverse image of an original reduced closed point, the second
projection of the product is an isomorphism onto the polynomial projective line. -/
theorem residualProduct_closedPoint_line {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (x : X) (closed : IsClosed ({x} : Set X)) :
    let p := projToSpecCoeff k 1
    let f := pullback.fst s p
    let g := pullback.snd s p
    let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    IsIso ((P.comap f).subschemeι ≫ g) := by
  intro p f g P
  let Q := P.comap f
  have singletonClosure : Closeds.closure ({x} : Set X) = ⟨{x},closed⟩ := by
    apply Closeds.ext
    exact closed.closure_eq
  have pointIdeal : (pointOfClosedPoint s x closed).ker = P :=
    (ker_pointOfClosedPoint_eq_vanishingIdeal k s closed).trans
      (congrArg Scheme.IdealSheafData.vanishingIdeal singletonClosure)
  have point : IsIso (P.subschemeι ≫ s) := by
    exact (congrArg (fun J : X.IdealSheafData => IsIso (J.subschemeι ≫ s)) pointIdeal).mp
      (isIso_subschemeι_ker_pointOfClosedPoint_comp k s closed)
  let u := Scheme.IdealSheafData.subschemeMap Q P f (P.le_map_comap f)
  have sq : IsPullback Q.subschemeι u f P.subschemeι :=
    isPullback_of_isClosedImmersion Q.subschemeι P.subschemeι u f
      (Scheme.IdealSheafData.subschemeMap_subschemeι Q P f (P.le_map_comap f)).symm
      (by rw [P.ker_subschemeι,Q.ker_subschemeι])
  exact (sq.paste_horiz (IsPullback.of_hasPullback s p).flip).isIso_fst_of_isIso point

/-- The reduced-point inverse image is a smooth integral curve of codimension
three in the fourfold, with its original-field structure map. -/
theorem residualProduct_closedPoint_codimension {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (x : X) (closed : IsClosed ({x} : Set X)) :
    let p := projToSpecCoeff k 1
    let f := pullback.fst s p
    let P := Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)
    let Q := P.comap f
    let W : Scheme.{u} := pullback s p
    IsIntegral Q.subscheme ∧ Smooth (Q.subschemeι ≫ f ≫ s) ∧ topologicalKrullDim Q.subscheme = 1 ∧
      ∃ irr : IsIrreducible (Q.support : Set W),
        codimension (⟨(Q.support : Set W),irr,Q.support.isClosed⟩ : IrreducibleCloseds W) = 3 := by
  intro p f P Q W
  let g := pullback.snd s p
  let q := Q.subschemeι ≫ g
  letI : IsIso q := residualProduct_closedPoint_line s x closed
  letI : IsIntegral (Proj (polyGrading k 1)) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : IsIntegral Q.subscheme := IsIntegral.of_isIso (asIso q).inv
  letI : SmoothOfRelativeDimension 1 p :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 1
  letI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  have tri : Q.subschemeι ≫ f ≫ s = q ≫ p := by
    simpa only [q,Category.assoc] using
      congrArg (fun h => Q.subschemeι ≫ h) (pullback.condition (f := s) (g := p))
  have smoothQ : Smooth (Q.subschemeι ≫ f ≫ s) := tri.symm ▸ (inferInstanceAs (Smooth (q ≫ p)))
  have dimQ : topologicalKrullDim Q.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso q)).isHomeomorph).trans
      ((Stacks.ProjectiveSpace.topologicalKrullDim_proj k (Fin 2)).trans (by norm_num))
  refine ⟨inferInstance,smoothQ,dimQ,?_⟩
  letI : MMP.Mori.IsVariety k s := inferInstanceAs (AlgebraicGeometry.IsVariety k s)
  letI : SmoothOfRelativeDimension 3 s := MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim
  letI : SmoothOfRelativeDimension 1 f := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s p))
  letI : SmoothOfRelativeDimension 4 (f ≫ s) :=
    AlgebraicGeometry.smoothOfRelativeDimension_comp (n := 1) (m := 3) f s
  letI : Smooth (f ≫ s) := SmoothOfRelativeDimension.smooth 4 (f ≫ s)
  let z := Q.subschemeι (genericPoint Q.subscheme)
  have gen : IsGenericPoint z (Set.range Q.subschemeι.base) := by
    simpa only [Set.image_univ,Q.subschemeι.isClosedEmbedding.isClosed_range.closure_eq] using
      (genericPoint_spec Q.subscheme).image Q.subschemeι.continuous
  have full : closure ({z} : Set W) = (Q.support : Set W) := gen.def.trans Q.range_subschemeι
  have irr : IsIrreducible (Q.support : Set W) := by
    rw [← full]
    exact isIrreducible_singleton.closure
  refine ⟨irr,?_⟩
  have same : (⟨Q.support,irr,Q.support.isClosed⟩ : IrreducibleCloseds W) =
      IrreducibleCloseds.closureSingleton z := by ext1; exact full.symm
  have eq := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k W (f ≫ s) z
  rw [topologicalKrullDimAt_eq_fiber_of_subsingleton (f ≫ s) z,
    fiberDimensionAt_eq_of_smoothOfRelativeDimension (f ≫ s) 4 z,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k W (f ≫ s) z,gen.def,
    topologicalKrullDim_range_eq Q.subschemeι,dimQ] at eq
  have stalk : ringKrullDim (W.presheaf.stalk z) = 3 :=
    (ENat.WithBot.natCast_add_cancel (c := 1)).mp
      (show (1 : WithBot ℕ∞) + _ = 1 + 3 from eq.symm)
  rw [same,← coheight_eq_codimension_closureSingleton]
  rw [ringKrullDim_stalk_eq_coheight] at stalk
  exact WithBot.coe_injective (stalk.trans (WithBot.coe_ofNat (α := ℕ∞) 3).symm)

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A reduced scheme mapping into the support of the complete base pulls every
original section to zero, including when the complete base is nonreduced. -/
theorem residualCentre_pullback_zero {Q X : Scheme.{u}} [IsReduced Q]
    (i : Q ⟶ X) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (inside : Set.range i ⊆ ((fixedCompleteBaseIdeal A).support : Set X)) (a : Γ(A,⊤)) :
    pullbackGlobalSections i A a = 0 := by
  apply (pullbackSection_eq_zero_iff_factorsThrough_zeroScheme X A a i).2
  apply (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support
    (zeroScheme X A a) i).2
  exact inside.trans (Scheme.IdealSheafData.support_antitone
    (le_iSup (fun b : Γ(A,⊤) => zeroScheme X A b) a))

/-- If restriction also surjects, the complete space of sections on the centre vanishes. -/
theorem residualCentre_sections_subsingleton {Q X : Scheme.{u}} [IsReduced Q]
    (i : Q ⟶ X) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (inside : Set.range i ⊆ ((fixedCompleteBaseIdeal A).support : Set X))
    (onto : Function.Surjective (pullbackGlobalSections i A)) :
    Subsingleton Γ((Scheme.Modules.pullback i).obj A,⊤) := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨a,ha⟩ := onto u
  obtain ⟨b,hb⟩ := onto v
  exact ha.symm.trans ((residualCentre_pullback_zero i A inside a).trans
    ((residualCentre_pullback_zero i A inside b).symm.trans hb))

/-- For a projection preserving the direct image of the structure sheaf, the
adjunction-unit surjection used for lc centres gives the same vanishing.
The supplied isomorphism allows a Cartier divisor sheaf on the ambient scheme. -/
theorem residualCentre_sections_subsingleton_of_unit {X Y Q : Scheme.{u}} [IsReduced Q]
    (p : Y ⟶ X) [IsIso p.c] (i : Q ⟶ Y) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (inside : Set.range (i ≫ p) ⊆ ((fixedCompleteBaseIdeal A).support : Set X))
    (L : Y.Modules) (e : L ≅ (Scheme.Modules.pullback p).obj A)
    (onto : Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).val.app (op ⊤))) :
    Subsingleton Γ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback p).obj A),⊤) := by
  let H := (Scheme.Modules.pullback p).obj A
  letI := isInvertible_pullbackObj p A
  have inY : Set.range i ⊆ ((fixedCompleteBaseIdeal H).support : Set Y) := by
    rw [fixedCompleteBaseIdeal_pullback_eq p A,Scheme.IdealSheafData.support_comap]
    rintro y ⟨z,rfl⟩
    exact inside ⟨z,rfl⟩
  have sur : Function.Surjective (pullbackGlobalSections i L) := by
    rw [pullbackGlobalSections_eq_unit]
    exact onto
  exact residualCentre_sections_subsingleton i H inY (DegreeOneResume.restrictionSurjectiveOfIso i e sur)

/-- An invertible sheaf restricted along a map factoring through an original
field-valued point is trivial on the entire source scheme. -/
theorem residualCentre_rationalFiber_trivial {k : Type u} [Field k] {Q X : Scheme.{u}}
    (r : Q ⟶ X) (q : Q ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X) (fac : q ≫ x = r)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    Nonempty ((Scheme.Modules.pullback r).obj A ≅ SheafOfModules.unit Q.ringCatSheaf) := by
  letI := isInvertible_pullbackObj x A
  obtain ⟨e⟩ := MMP.Mori.nonempty_iso_unit_of_subsingleton ((Scheme.Modules.pullback x).obj A)
    (IsLocalRing.closedPoint k)
  exact ⟨(Scheme.Modules.pullbackCongr fac.symm).app A ≪≫
    ((Scheme.Modules.pullbackComp q x).app A).symm ≪≫
    (Scheme.Modules.pullback q).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso q⟩

/-- The fibre line has a nonzero global section even when all original
sections vanish at the point. The source is only required to be nonempty. -/
theorem residualCentre_rationalFiber_nontrivial {k : Type u} [Field k] {Q X : Scheme.{u}}
    [Nonempty Q] (r : Q ⟶ X) (q : Q ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X) (fac : q ≫ x = r)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    Nontrivial Γ((Scheme.Modules.pullback r).obj A,⊤) := by
  obtain ⟨triv⟩ := residualCentre_rationalFiber_trivial r q x fac A
  let z : Q := Classical.choice inferInstance
  letI : Nonempty (⊤ : Q.Opens) := ⟨⟨z,trivial⟩⟩
  letI : Nontrivial Γ(Q,⊤) := Scheme.component_nontrivial Q ⊤
  let compare : Γ((Scheme.Modules.pullback r).obj A,⊤) ≃ Γ(Q,⊤) :=
    (sectionsLinearEquivOfIso triv ⊤).toEquiv
  exact compare.surjective.nontrivial

/-- A nonempty reduced centre for which the lc extension conclusion holds cannot
project through a single original-field point of the base locus. -/
theorem residualCentre_projection_not_point {k : Type u} [Field k] {X Y Q : Scheme.{u}}
    [IsReduced Q] [Nonempty Q] (p : Y ⟶ X) [IsIso p.c] (i : Q ⟶ Y)
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (inside : Set.range (i ≫ p) ⊆ ((fixedCompleteBaseIdeal A).support : Set X))
    (L : Y.Modules) (e : L ≅ (Scheme.Modules.pullback p).obj A)
    (onto : Function.Surjective (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app L).val.app (op ⊤)))
    (q : Q ⟶ Spec (.of k)) (x : Spec (.of k) ⟶ X) : q ≫ x ≠ i ≫ p := by
  intro fac
  have zero := residualCentre_sections_subsingleton_of_unit p i A inside L e onto
  letI := residualCentre_rationalFiber_nontrivial (i ≫ p) q x fac A
  let compare : Γ((Scheme.Modules.pullback i).obj ((Scheme.Modules.pullback p).obj A),⊤) ≃
      Γ((Scheme.Modules.pullback (i ≫ p)).obj A,⊤) :=
    (sectionsLinearEquivOfIso ((Scheme.Modules.pullbackComp i p).app A) ⊤).toEquiv
  obtain ⟨a,ne⟩ := exists_ne (0 : Γ((Scheme.Modules.pullback (i ≫ p)).obj A,⊤))
  exact ne ((compare.subsingleton_congr.mp zero).elim a 0)

/-- For a reduced centre, containment of its projected image in an original
closed point already gives the scheme-level factorization through `Spec k`. -/
theorem residualCentre_factors_of_singleton {k : Type u} [Field k] [IsAlgClosed k]
    {Q X : Scheme.{u}} [IsReduced Q] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (r : Q ⟶ X) (x : X) (closed : IsClosed ({x} : Set X)) (atPoint : Set.range r ⊆ {x}) :
    ∃ q : Q ⟶ Spec (.of k), q ≫ pointOfClosedPoint s x closed = r := by
  let a := pointOfClosedPoint s x closed
  letI : IsClosedImmersion a := isClosedImmersion_pointOfClosedPoint k s closed
  have supp : (a.ker.support : Set X) = {x} := by
    rw [show a.ker.support = Closeds.closure ({x} : Set X) from support_ker_pointOfClosedPoint k s closed]
    exact closed.closure_eq
  have lift := (Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support a.ker r).2
    (supp.symm ▸ atPoint)
  have h := (factorsThrough_ideal_iff_ideal_le_ker a.ker r).1 lift
  exact ⟨IsClosedImmersion.lift a r h, IsClosedImmersion.lift_fac a r h⟩

end FanoThreefolds.PanelE

end

section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample (tensorPowModule)
open Stacks.SheafOfModules (schemeTensor)

universe u

namespace FanoThreefolds.PanelE

private theorem centrePicardInvertible {Q : Scheme.{u}} (L : Q.Modules)
    [h : Stacks.Ample.IsInvertibleModule Q L] :
    Stacks.SheafOfModules.IsInvertible Q.presheaf Q.ringCatIsSheaf L :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).2 h

/-- The class of the actual meromorphic divisor sheaf respects addition of Cartier divisors. -/
private noncomputable def centreCartierClass (Q : Scheme.{u}) : Q.CartierDivisor →+ Q.picardGroup := by
  let S := fun D : Q.CartierDivisor => MMP.CartierDivisor.sheaf D
  refine AddMonoidHom.mk' (fun D => pointLineClass (S D)) ?_
  intro C D
  let hC := centrePicardInvertible (S C)
  let hD := centrePicardInvertible (S D)
  have mult : S (C + D) ≅ schemeTensor Q (S C) (S D) :=
    (MMP.CartierDivisorSheaf.sheafMulIso C D).symm
  exact ((Q.picardClass_eq_iff (S (C+D)) (schemeTensor Q (S C) (S D))
    (centrePicardInvertible _) (Stacks.SheafOfModules.isInvertible_schemeTensor Q _ _ hC hD)).2
    ⟨mult⟩).trans (Stacks.SheafOfModules.picardClass_schemeTensor Q _ _ hC hD)

set_option backward.isDefEq.respectTransparency false in
/-- A cleared tensor identity gives the integral ample Cartier gap on the centre for any
chosen Cartier representative of H. The centre can be contained in the ambient divisor. -/
theorem residualCentre_cartier_gap_for {Q : Scheme.{u}} [IsIntegral Q]
    (H T G : Q.Modules) [Stacks.Ample.IsInvertibleModule Q H]
    [Stacks.Ample.IsInvertibleModule Q T] [Stacks.Ample.IsInvertibleModule Q G]
    (N : Q.CartierDivisor) (eN : MMP.CartierDivisor.sheaf N ≅ H)
    (m : ℕ) (ample : Stacks.Ample.IsAmple Q G)
    (mixed : tensorPowModule Q H (m : ℤ) ≅ schemeTensor Q T G) :
    ∃ A : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf A) ∧
      Nonempty (MMP.CartierDivisor.sheaf (m • N - A) ≅ T) := by
  obtain ⟨D, ⟨eT⟩⟩ := MMP.CartierDivisor.exists_nonempty_iso_sheaf T
  have hN : centreCartierClass Q N = pointLineClass H :=
    (Q.picardClass_eq_iff (MMP.CartierDivisor.sheaf N) H (centrePicardInvertible _)
      (centrePicardInvertible _)).2 ⟨eN⟩
  have hD : centreCartierClass Q D = pointLineClass T :=
    (Q.picardClass_eq_iff (MMP.CartierDivisor.sheaf D) T (centrePicardInvertible _)
      (centrePicardInvertible _)).2 ⟨eT.symm⟩
  let hT := centrePicardInvertible T
  let hG := centrePicardInvertible G
  have tensorClass : pointLineClass (tensorPowModule Q H (m : ℤ)) =
      pointLineClass T + pointLineClass G :=
    ((Q.picardClass_eq_iff _ (schemeTensor Q T G) (centrePicardInvertible _)
      (Stacks.SheafOfModules.isInvertible_schemeTensor Q T G hT hG)).2 ⟨mixed⟩).trans
      (Stacks.SheafOfModules.picardClass_schemeTensor Q T G hT hG)
  have sum : m • pointLineClass H = pointLineClass T + pointLineClass G := by
    have power : pointLineClass (tensorPowModule Q H (m : ℤ)) =
        (m : ℤ) • pointLineClass H := PanelB.DegreeBound.amplePower_picardClass H _
    rw [natCast_zsmul] at power
    exact power.symm.trans tensorClass
  have ampleClass : centreCartierClass Q (m • N - D) = pointLineClass G := by
    rw [map_sub, map_nsmul, hN, hD, sum]
    abel
  obtain ⟨eA⟩ := (Q.picardClass_eq_iff (MMP.CartierDivisor.sheaf (m • N - D)) G
    (centrePicardInvertible _) hG).1 ampleClass
  refine ⟨m • N - D, (Stacks.RelativeVeryAmple.isAmple_congr _ _ eA).2 ample, ?_⟩
  have cancel : m • N - (m • N - D) = D := by abel
  rw [cancel]
  exact ⟨eT.symm⟩

/-- Given the ambient integral Cartier multiple E and the mixed line on Q, the divisor
N represents the prescribed line H, including any pullback of the Stein curve's dualizing line. -/
theorem residualCentre_divisorial_gap {X Q : Scheme.{u}} [IsIntegral Q]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (i : Q ⟶ X) (E : MMP.Mori.Divisor X) (cart : E.IsCartier)
    (H G : Q.Modules) [Stacks.Ample.IsInvertibleModule Q H] [Stacks.Ample.IsInvertibleModule Q G]
    (m : ℕ) (ample : Stacks.Ample.IsAmple Q G)
    (mixed : tensorPowModule Q H (m : ℤ) ≅ schemeTensor Q ((Scheme.Modules.pullback i).obj E.divisorialSheaf) G) :
    ∃ N : Q.CartierDivisor, Nonempty (MMP.CartierDivisor.sheaf N ≅ H) ∧
      ∃ A : Q.CartierDivisor, Stacks.Ample.IsAmple Q (MMP.CartierDivisor.sheaf A) ∧
        Nonempty (MMP.CartierDivisor.sheaf (m • N - A) ≅ (Scheme.Modules.pullback i).obj E.divisorialSheaf) := by
  letI := cart.isInvertibleModule_divisorialSheaf
  letI := Stacks.InvertiblePullback.isInvertibleModule_schemeModulesPullback i E.divisorialSheaf
  obtain ⟨N, ⟨eN⟩⟩ := MMP.CartierDivisor.exists_nonempty_iso_sheaf H
  exact ⟨N, ⟨eN.symm⟩, residualCentre_cartier_gap_for H _ G N eN.symm m ample mixed⟩

/-- Vanishing for a Cartier representative transfers to the original sheaf in every degree. -/
theorem residualCentre_cartier_cohomology {Q : Scheme.{u}} (N : Q.CartierDivisor)
    (H : Q.Modules) (e : MMP.CartierDivisor.sheaf N ≅ H) (n : ℕ)
    (zero : IsZero (Hgroup Q.ringCatSheaf ⊤ n (MMP.CartierDivisor.sheaf N))) :
    IsZero (Hgroup Q.ringCatSheaf ⊤ n H) :=
  zero.of_iso ((Hfunctor Q.ringCatSheaf ⊤ n).mapIso e.symm)

end FanoThreefolds.PanelE

end

