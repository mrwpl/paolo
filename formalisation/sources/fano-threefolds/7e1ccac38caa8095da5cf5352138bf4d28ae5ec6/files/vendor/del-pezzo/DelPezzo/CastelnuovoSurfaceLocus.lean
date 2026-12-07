import DelPezzo.Cohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.OverAField
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyConstant
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.ProperFlatFibreGenus
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace DelPezzo

attribute [local instance] HasDerivedCategory.standard

private theorem dimensionAt_fieldPoint_eq {Z B T : Scheme.{u}} {K : Type u} [Field K]
    (f : Z ⟶ B) [LocallyOfFiniteType f] (p : Spec (.of K) ⟶ B) (j : T ⟶ Z) (t : T ⟶ Spec (.of K))
    (h : IsPullback j t f p) :
    f.fiberDimension (p (IsLocalRing.closedPoint K)) = topologicalKrullDim T := by
  let z := IsLocalRing.closedPoint K
  have eqdim := congrFun (Scheme.Hom.fiberDimension_eq_of_isPullback h) z
  letI : IsIso (t.fiberι z) :=
    isIso_fiberι_of_isIso_fromSpecResidueField t z (isIso_fromSpecResidueField_of_field K z)
  exact eqdim.symm.trans (IsHomeomorph.topologicalKrullDim_eq _
    (Scheme.homeoOfIso (asIso (t.fiberι z))).isHomeomorph)

/-- In a smooth proper family, an integral surface over an algebraically closed field
has an open neighbourhood in the base on which every field-valued fibre is a smooth,
proper, geometrically integral surface. The marked coefficient fields can be arbitrary.
The two open conditions are dimension two and rank one of global functions. -/
theorem exists_mem_open_smooth_integral_surface_fibres {Z B X : Scheme.{u}}
    (f : Z ⟶ B) [Smooth f] [IsProper f] {k : Type u} [Field k] [IsAlgClosed k]
    (b : Spec (.of k) ⟶ B) (i : X ⟶ Z) (s : X ⟶ Spec (.of k))
    (hb : IsPullback i s f b) [IsIntegral X] (hd : topologicalKrullDim X = 2) :
    ∃ U : B.Opens, b (IsLocalRing.closedPoint k) ∈ U ∧
      ∀ (K : Type u) [Field K] (p : Spec (.of K) ⟶ B) (T : Scheme.{u})
        (j : T ⟶ Z) (t : T ⟶ Spec (.of K)), IsPullback j t f p →
          p (IsLocalRing.closedPoint K) ∈ U →
          IsProper t ∧ Smooth t ∧ GeometricallyIntegral t ∧ IsIntegral T ∧
            topologicalKrullDim T = 2 := by
  letI : IsSeparated f := IsProper.toIsSeparated
  letI : UniversallyClosed f := IsProper.toUniversallyClosed
  letI : QuasiCompact f := AlgebraicGeometry.instQuasiCompactOfUniversallyClosed (f := f)
  letI : QuasiSeparated f := AlgebraicGeometry.IsSeparated.instQuasiSeparated f
  let hf : FinitePresentation f := FinitePresentation.mk (f := f) inferInstance inferInstance inferInstance
  let β := DerivedFibreBetti.derivedFiberBetti B
    (ProperFlatFibreEulerCharacteristic.derivedPushforwardModule f (SheafOfModules.unit Z.ringCatSheaf))
    (C1590Private.isPseudoCoherent_derivedPushforwardModule_unit f hf) 0
  let V : B.Opens := ⟨{y | β y = 1}, C1590Private.isOpen_setOf_derivedFiberBetti_zero_eq_one f hf⟩
  let W : B.Opens := ⟨{y | f.fiberDimension y = 2}, (isLocallyConstant_fiberDimension f hf).isOpen_fiber 2⟩
  letI : IsProper s := MorphismProperty.of_isPullback (P := @IsProper) hb (inferInstance : IsProper f)
  letI : IsIso s.appTop := (isIso_comp_left_iff _ _).1 (structureSheaf_global_constants s)
  have hV : b (IsLocalRing.closedPoint k) ∈ V :=
    (C1590Private.bijective_appTop_iff_derivedFiberBetti_zero_eq_one f hf k b i s hb (IsLocalRing.closedPoint k)).1
      ((ConcreteCategory.isIso_iff_bijective s.appTop).1 inferInstance)
  refine ⟨V ⊓ W, ⟨hV, (dimensionAt_fieldPoint_eq f b i s hb).trans hd⟩, ?_⟩
  intro K _ p T j t h hmem
  letI ht : Smooth t := MorphismProperty.of_isPullback (P := @Smooth) h (inferInstance : Smooth f)
  letI : IsProper t := MorphismProperty.of_isPullback (P := @IsProper) h (inferInstance : IsProper f)
  have bij := (C1590Private.bijective_appTop_iff_derivedFiberBetti_zero_eq_one f hf K p j t h
    (IsLocalRing.closedPoint K)).2 hmem.1
  letI : IsIso t.appTop := (ConcreteCategory.isIso_iff_bijective _).2 bij
  have hglobals : IsIso ((Scheme.ΓSpecIso (.of K)).inv ≫ t.appTop) := inferInstance
  letI hgeom : GeometricallyIntegral t :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral K t
      (@isGeometricallyNormal_of_smooth K _ _ t ht)).out 1 4).mp hglobals
  exact ⟨inferInstance, ht, hgeom, GeometricallyIntegral.isIntegral_of_subsingleton t,
    (dimensionAt_fieldPoint_eq f p j t h).symm.trans hmem.2⟩

end DelPezzo
