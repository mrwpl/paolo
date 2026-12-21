import DelPezzo.CastelnuovoConicSplitting
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.GenericFibre
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.OverAField
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyConstant
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProperFlatFibreGenus
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart
open AlgebraicGeometry.ProperFlatFibreEulerCharacteristic

universe u

namespace DelPezzo

noncomputable section

/-- A smooth fibre at a field-valued point of a proper flat family spreads smoothness
to the generic fibre. Properness projects the closed complement of the smooth locus. -/
theorem smooth_genericFibre_of_smoothFibre {X B T : Scheme.{u}} [IrreducibleSpace B]
    (f : X ⟶ B) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ B) (i : T ⟶ X) (g : T ⟶ Spec (.of K))
    (pb : IsPullback i g f t) [Smooth g] : Smooth (f.fiberToSpecResidueField (genericPoint B)) := by
  let η := genericPoint B
  let s := IsLocalRing.closedPoint K
  let bad : Set B := f '' (f.smoothLocus : Set X)ᶜ
  have ho : IsOpen badᶜ := (f.isClosedMap _ f.smoothLocus.2.isClosed_compl).isOpen_compl
  have ht : t s ∉ bad := by
    rintro ⟨x, hx, hxt⟩
    have hx' : x ∈ Set.range (pullback.fst f t) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨s, hxt.symm⟩
    obtain ⟨z, hz⟩ := hx'
    have hi : i (pb.isoPullback.inv z) = x := by
      rw [← Scheme.Hom.comp_apply, pb.isoPullback_inv_fst, hz]
    have hm : pb.isoPullback.inv z ∈ i ⁻¹ᵁ f.smoothLocus := by
      rw [← Scheme.Hom.smoothLocus_eq_preimage_of_isPullback pb (Or.inl inferInstance),
        g.smoothLocus_eq_top]
      trivial
    exact hx (hi ▸ hm)
  have hη : η ∉ bad := (genericPoint_specializes (t s)).mem_open ho ht
  letI : LocallyOfFinitePresentation (f.fiberToSpecResidueField η) :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f (B.fromSpecResidueField η)))
  change Smooth (pullback.snd f (B.fromSpecResidueField η))
  rw [← Scheme.Hom.smoothLocus_eq_top_iff,
    Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback f (B.fromSpecResidueField η)) (Or.inl inferInstance)]
  refine eq_top_iff.mpr (fun x _ => ?_)
  change f.fiberι η x ∈ f.smoothLocus
  by_contra hx
  have hmem := Set.mem_range_self (f := f.fiberι η) x
  rw [f.range_fiberι] at hmem
  exact hη ⟨f.fiberι η x, hx, hmem⟩

attribute [local instance] HasDerivedCategory.standard

/-- In a proper flat family of finite presentation, one fibre with constant field and
vanishing first structure-sheaf cohomology forces both properties at the generic point. -/
theorem constants_genus_genericFibre_of_fibre {X B T : Scheme.{u}} [IrreducibleSpace B]
    (f : X ⟶ B) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ B) (i : T ⟶ X) (g : T ⟶ Spec (.of K))
    (pb : IsPullback i g f t) (hc : Function.Bijective g.appTop) (hg : genus g = 0) :
    Function.Bijective (f.fiberToSpecResidueField (genericPoint B)).appTop ∧
      genus (f.fiberToSpecResidueField (genericPoint B)) = 0 := by
  let η := genericPoint B
  let s := IsLocalRing.closedPoint K
  let L := B.residueField η
  let u := IsLocalRing.closedPoint L
  let hpb := IsPullback.of_hasPullback f (B.fromSpecResidueField η)
  let hf : FinitePresentation f := FinitePresentation.mk inferInstance inferInstance inferInstance
  let β := DerivedFibreBetti.derivedFiberBetti B
    (derivedPushforwardModule f (SheafOfModules.unit X.ringCatSheaf))
    (C1590Private.isPseudoCoherent_derivedPushforwardModule_unit f hf)
  have hpt : (B.fromSpecResidueField η) u = η := B.fromSpecResidueField_apply η u
  have h0s : β 0 (t s) = 1 :=
    (C1590Private.bijective_appTop_iff_derivedFiberBetti_zero_eq_one f hf K t i g pb s).1 hc
  have h0η : β 0 η = 1 :=
    (genericPoint_specializes (t s)).mem_open
      (C1590Private.isOpen_setOf_derivedFiberBetti_zero_eq_one f hf) h0s
  have h1s : β 1 (t s) = 0 := by
    exact (C1590Private.derivedFiberBetti_eq_finrank_cohomologyOverField f hf K t i g pb s 1).trans
      ((finrank_cohomologyOverField_one_unit_eq_genus K g).trans hg)
  have hopen : IsOpen ((β 1) ⁻¹' Set.Iio 1) :=
    (upperSemicontinuous_iff_isOpen_preimage.1
      (DerivedFibreBetti.upperSemicontinuous_derivedFiberBetti B _ _ 1)) 1
  have h1ηlt : β 1 η < 1 :=
    (genericPoint_specializes (t s)).mem_open hopen (by change β 1 (t s) < 1; omega)
  have h1η : β 1 η = 0 := by omega
  constructor
  · apply (C1590Private.bijective_appTop_iff_derivedFiberBetti_zero_eq_one f hf L
      (B.fromSpecResidueField η) (f.fiberι η) (f.fiberToSpecResidueField η) hpb u).2
    simpa only [hpt] using h0η
  · have h := (C1590Private.derivedFiberBetti_eq_finrank_cohomologyOverField f hf L
        (B.fromSpecResidueField η) (f.fiberι η) (f.fiberToSpecResidueField η) hpb u 1).trans
      (finrank_cohomologyOverField_one_unit_eq_genus L (f.fiberToSpecResidueField η))
    change β 1 ((B.fromSpecResidueField η) u) = _ at h
    rw [hpt, h1η] at h
    exact h.symm

/-- In a proper flat finitely presented family over a connected base, every fibre has
the same dimension as any given cartesian fibre over a field-valued point. -/
theorem dimension_fibre_eq_of_fieldValuedFibre {X B T : Scheme.{u}} [PreconnectedSpace B]
    (f : X ⟶ B) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ B) (i : T ⟶ X) (g : T ⟶ Spec (.of K))
    (pb : IsPullback i g f t) (y : B) : topologicalKrullDim ↥(f.fiber y) = topologicalKrullDim T := by
  let s := IsLocalRing.closedPoint K
  letI : QuasiSeparated f := @IsSeparated.instQuasiSeparated _ _ f IsProper.toIsSeparated
  let hf := FinitePresentation.mk (f := f) inferInstance inferInstance inferInstance
  have hlc := (isLocallyConstant_fiberDimension f hf).apply_eq_of_preconnectedSpace y (t s)
  have hdim := congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback pb) s
  letI : IsIso (g.fiberι s) := isIso_fiberι_of_isIso_fromSpecResidueField g s
    (isIso_fromSpecResidueField_of_field K s)
  exact hlc.trans (hdim.symm.trans (IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (asIso (g.fiberι s))).isHomeomorph))

/-- A birational isomorphism between bases also birationally identifies their relative
affine spaces, with the original scalar morphisms. -/
theorem birationalOver_affineSpace_birationalBases {S B C : Scheme.{u}} [IsIntegral B]
    [IsIntegral C] (j : Type u) {q : B ⟶ S} {r : C ⟶ S} (h : Scheme.BirationalOver q r) :
    Scheme.BirationalOver ((AffineSpace j B ↘ B) ≫ q) ((AffineSpace j C ↘ C) ≫ r) := by
  obtain ⟨p, hp⟩ := h
  let U := p.source.toScheme
  let a := p.source.ι
  let b := p.iso.hom ≫ p.target.ι
  have he : b ≫ r = a ≫ q := by simpa only [a, b, Category.assoc] using hp
  letI : Nonempty U := p.dense_source.nonempty.to_subtype
  letI : Nonempty (AffineSpace j U) :=
    ⟨((AffineSpace j U ↘ U).surjective (Classical.arbitrary U)).choose⟩
  let m := AffineSpace.map j a
  let n := AffineSpace.map j b
  letI : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (AffineSpace.isPullback_map (n := j) a).flip inferInstance
  letI : IsOpenImmersion n := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (AffineSpace.isPullback_map (n := j) b).flip inferInstance
  letI : IsDominant m := ⟨m.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : IsDominant n := ⟨n.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let s := (AffineSpace j U ↘ U) ≫ a ≫ q
  have hm : m ≫ (AffineSpace j B ↘ B) ≫ q = s := AffineSpace.map_over_assoc a q
  have hn : n ≫ (AffineSpace j C ↘ C) ≫ r = s := by
    change AffineSpace.map j b ≫ (AffineSpace j C ↘ C) ≫ r = _
    rw [AffineSpace.map_over_assoc, he]
  exact (m.birationalOver _ s hm).symm.trans (n.birationalOver _ s hn)

/-- A proper flat family with a projective-line fibre over a rational integral base
has integral total space birational over the ground field to the projective plane. The
base may be an open rational curve. Neither integrality nor dimension of the family is
assumed. -/
theorem isIntegral_and_birationalOver_projectivePlane_of_projectiveLineFibre_rationalBase
    (k : Type u) [Field k] [IsAlgClosed k] {B X : Scheme.{u}} [IsIntegral B]
    (q : B ⟶ Spec (.of k)) [LocallyOfFiniteType q]
    (hB : Scheme.BirationalOver q (projToSpecCoeff k 1)) (f : X ⟶ B)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ B) (i : AlgebraicGeometry.Proj (polyGrading K 1) ⟶ X)
    (pb : IsPullback i (projToSpecCoeff K 1) f t) :
    IsIntegral X ∧ Scheme.BirationalOver (f ≫ q) (projToSpecCoeff k 2) := by
  let η := genericPoint B
  let L := B.residueField η
  let g := f.fiberToSpecResidueField η
  letI : Smooth (projToSpecCoeff K 1) := smooth_projToSpecCoeff K 1
  letI : IsProper g := MorphismProperty.of_isPullback (P := @IsProper)
    (IsPullback.of_hasPullback f (B.fromSpecResidueField η)) inferInstance
  letI hgsmooth : Smooth g := smooth_genericFibre_of_smoothFibre f t i (projToSpecCoeff K 1) pb
  letI : IsIso (projToSpecCoeff K 1).appTop := (isIso_comp_left_iff _ _).1
    (isIso_globalSections_projToSpecCoeff (k := K) 1)
  obtain ⟨hconstants, hgenus⟩ := constants_genus_genericFibre_of_fibre f t i (projToSpecCoeff K 1) pb
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance) (Stacks.Curves.genus_projToSpecCoeff_one K)
  letI : IsIso g.appTop := (ConcreteCategory.isIso_iff_bijective _).2 hconstants
  have hglobal : IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ g.appTop) := inferInstance
  letI : GeometricallyIntegral g :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral L g
      (@isGeometricallyNormal_of_smooth L _ _ g hgsmooth)).out 1 4).mp hglobal
  letI : IsIntegral (f.fiber η) := GeometricallyIntegral.isIntegral_of_subsingleton g
  letI : IsIntegral X := isIntegral_of_flat_of_isIntegral_genericFiber f
  letI : IsDominant f := ⟨f.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  letI : AlgebraicGeometry.IsVariety L g := ⟨⟩
  letI : IsCurve L g := (isCurve_iff L g).2 ⟨inferInstance,
    (dimension_fibre_eq_of_fieldValuedFibre f t i (projToSpecCoeff K 1) pb η).trans
      (Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin K (r := 2) two_pos)⟩
  obtain ⟨_, eres, _⟩ := residueFieldIso_of_birationalOver q (projToSpecCoeff k 1) hB
  have hC : IsCField L 1 := (isCField_projectiveLine_genericResidueField k).of_ringEquiv
    eres.commRingCatIsoToRingEquiv.symm
  obtain ⟨eline, hline⟩ := exists_iso_projectiveLine_of_genusZero_isCField L hC g hgenus
  let I := ULift.{u} (Fin 1)
  let S := Spec (.of k)
  let A := AffineSpace I S
  let a : A ⟶ S := A ↘ S
  let d : AffineSpace I B ⟶ B := AffineSpace I B ↘ B
  let p := AffineSpace.isPullback_map (n := I) (B.fromSpecResidueField η)
  have hη : Scheme.BirationalOver g (d.fiberToSpecResidueField η) :=
    (eline.hom.birationalOver _ _ hline).trans
      ((birationalOver_affineSpace_polynomialProjectiveSpace L 1 (Equiv.ulift : I ≃ Fin 1)).symm.trans
        (p.isoPullback.hom.birationalOver _ _ p.isoPullback_hom_snd))
  have hBA : Scheme.BirationalOver q a :=
    hB.trans (birationalOver_affineSpace_polynomialProjectiveSpace k 1 (Equiv.ulift : I ≃ Fin 1)).symm
  exact ⟨inferInstance, (birationalOver_of_birationalGenericFibres q f d hη).trans
    ((birationalOver_affineSpace_birationalBases I hBA).trans
      (birationalOver_affineLineOverCurve_projectivePlane a (𝟙 A) (Category.id_comp a)))⟩

/-- The affine parameter line used by the pencil incidence has this reconstruction
without supplying a dimension, a component, a generic-fibre parametrisation or a
rational section of the family. -/
theorem isIntegral_and_birationalOver_projectivePlane_of_projectiveLineFibre_affineBase
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f] {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ AffineSpace (ULift.{u} Unit) (Spec (.of k)))
    (i : AlgebraicGeometry.Proj (polyGrading K 1) ⟶ X)
    (pb : IsPullback i (projToSpecCoeff K 1) f t) :
    IsIntegral X ∧ Scheme.BirationalOver (f ≫ (AffineSpace (ULift.{u} Unit) (Spec (.of k)) ↘ Spec (.of k)))
      (projToSpecCoeff k 2) :=
  isIntegral_and_birationalOver_projectivePlane_of_projectiveLineFibre_rationalBase k _
    (birationalOver_affineSpace_polynomialProjectiveSpace k 1 (Equiv.ofUnique _ _)) f t i pb

/-- The same reconstruction for a projective-line parameter space. -/
theorem birationalOver_projectivePlane_of_projectiveLineFibre (k : Type u) [Field k]
    [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    {K : Type u} [Field K] (t : Spec (.of K) ⟶ AlgebraicGeometry.Proj (polyGrading k 1))
    (i : AlgebraicGeometry.Proj (polyGrading K 1) ⟶ X)
    (pb : IsPullback i (projToSpecCoeff K 1) f t) :
    Scheme.BirationalOver (f ≫ projToSpecCoeff k 1) (projToSpecCoeff k 2) := by
  letI : Smooth (projToSpecCoeff k 1) := smooth_projToSpecCoeff k 1
  exact (isIntegral_and_birationalOver_projectivePlane_of_projectiveLineFibre_rationalBase k _
    (.refl _) f t i pb).2

end

end DelPezzo
