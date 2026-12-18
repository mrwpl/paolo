import FanoThreefolds.PanelEProjectionChart
import FanoThreefolds.PanelEProjectionConeVertex
import FanoThreefolds.PanelEProjectionCoefficients
import FanoThreefolds.PanelEFiniteNormalization
import StacksFrontier.AlgebraicGeometry.Properties.Regular

section
open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelE

open ConeVertex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem fieldSpan_of_chartGenerators {k A L : Type u} [Field k] [CommRing A]
    [Field L] [Algebra k A] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
    [IsFractionRing A L] {m : ℕ} (x : Fin m → A)
    (h : Algebra.adjoin k (Set.range x) = ⊤) :
    IntermediateField.adjoin k (Set.range fun j => algebraMap A L (x j)) = ⊤ := by
  let D := IntermediateField.adjoin k (Set.range fun j => algebraMap A L (x j))
  have contain : Algebra.adjoin k (Set.range x) ≤ D.toSubalgebra.comap
      (IsScalarTower.toAlgHom k A L) := by
    apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩
  have mem (p : A) : algebraMap A L p ∈ D := contain
    (by rw [h]; trivial : p ∈ Algebra.adjoin k (Set.range x))
  apply top_unique
  intro z _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective A z
  exact D.div_mem (mem p) (mem q)

set_option maxHeartbeats 500000 in
/-- A normalized chart is uniquely determined over the ground field by an isomorphism
from the affine cone before normalization. Both fraction fields are the actual ones. -/
theorem normalizedChart_coneIso
    {k A B L K : Type u} [Field k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [Field L] [Algebra k A] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] [Algebra A L] [Algebra B L]
    [IsScalarTower A B L] [IsFractionRing A L] [IsFractionRing B L]
    [IsDomain B] [IsIntegrallyClosed B] [Algebra.IsIntegral A B]
    {m : ℕ} (a : Fin m → K) (o : Fin m) (one : a o = 1)
    (slopes : IntermediateField.adjoin k (Set.range a) = ⊤)
    (chart : coneRing k a ≃ₐ[k] A) :
    Nonempty (normalConeRing k a ≃ₐ[k] B) := by
  let T := coneRing k a
  letI : Algebra T A := chart.toRingHom.toAlgebra
  letI : Algebra T B := ((algebraMap A B).comp chart.toRingHom).toAlgebra
  letI : Algebra T L := ((algebraMap A L).comp chart.toRingHom).toAlgebra
  letI : IsScalarTower T A B := .of_algebraMap_eq' rfl
  letI : IsScalarTower T B L := .of_algebraMap_eq fun t => IsScalarTower.algebraMap_apply A B L (chart t)
  letI : IsScalarTower k T B := .of_algebraMap_eq fun z => by
    change algebraMap k B z = algebraMap A B (chart (algebraMap k T z))
    rw [chart.commutes, ← IsScalarTower.algebraMap_apply k A B]
  letI : Algebra.IsIntegral T A := ⟨fun z => by
    obtain ⟨t,rfl⟩ := chart.surjective z
    exact isIntegral_algebraMap (x := t)⟩
  letI : Algebra.IsIntegral T B := Algebra.IsIntegral.trans A
  letI : IsFractionRing T L := IsFractionRing.of_ringEquiv_left chart.toRingEquiv (fun _ => rfl)
  let e₁ : integralClosure T (Polynomial K) ≃ₐ[T] integralClosure T (FractionRing T) :=
    coneNormalizationEquiv k a o one slopes
  let e₂ : integralClosure T (FractionRing T) ≃ₐ[T] integralClosure T L :=
    (IsLocalization.algEquiv (nonZeroDivisors (↥T)) (FractionRing T) L).mapIntegralClosure
  letI : IsIntegralClosure B (↥T) L := IsIntegralClosure.of_isIntegrallyClosed B (↥T) L
  letI : IsScalarTower (↥T) (↥(integralClosure T L)) L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e₃ : B ≃ₐ[T] integralClosure T L :=
    IsIntegralClosure.equiv (R := ↥T) (A := B) (B := L) (A' := ↥(integralClosure T L))
  let E := (e₁.trans e₂).trans e₃.symm
  refine ⟨AlgEquiv.ofRingEquiv (R := k) (f := (show ↥(normalConeRing k a) ≃+* B from E.toRingEquiv)) ?_⟩
  intro z
  change E (algebraMap T (integralClosure T (Polynomial K)) (algebraMap k T z)) = algebraMap k B z
  exact (E.commutes _).trans (IsScalarTower.algebraMap_apply k T B z).symm

set_option maxHeartbeats 800000 in
/-- A finite normal cover with the same function field cannot contract a
projection direction algebraically at a smooth vertex if more than dim(X)
independent coordinates occur. The smoothness belongs to the supplied chart;
it is transported across the actual original-field normalization isomorphism. -/
theorem smoothBirationalChart_no_directionDrop
    {k A B L : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field L] [Algebra k A] [Algebra k B]
    [Algebra k L] [Algebra A B] [Algebra A L] [Algebra B L]
    [IsScalarTower k A B] [IsScalarTower k A L] [IsScalarTower A B L]
    [IsFractionRing A L] [IsFractionRing B L] [IsIntegrallyClosed B]
    [Algebra.IsIntegral A B]
    [Smooth (Spec.map (CommRingCat.ofHom (algebraMap k B)))]
    {n m : ℕ} (dim : topologicalKrullDim (Spec (.of B)) = (n : WithBot ℕ∞))
    (x : Fin m → A) (gen : Algebra.adjoin k (Set.range x) = ⊤)
    (ind : LinearIndependent k x) (o : Fin m) (excess : n < m) :
    ¬ Algebra.trdeg k (directionField k (fun j => algebraMap A L (x j)) o) < Algebra.trdeg k L := by
  classical
  let v := fun j => algebraMap A L (x j)
  have inj := IsFractionRing.injective A L
  have v_ind : LinearIndependent k v :=
    ind.map' (IsScalarTower.toAlgHom k A L).toLinearMap (LinearMap.ker_eq_bot.mpr inj)
  have nz : v o ≠ 0 := v_ind.ne_zero o
  intro drop
  let K := directionField k v o
  let a := directionCoordinate k v o
  have span := fieldSpan_of_chartGenerators (L := L) x gen
  obtain ⟨e,he⟩ := projectionChart_coneEquiv k v o nz span drop
  let g := IsScalarTower.toAlgHom k A L
  have gen_map : Algebra.adjoin k (Set.range v) = g.range := by
    have image : g '' Set.range x = Set.range v := (Set.range_comp ..).symm
    rw [← image, Algebra.adjoin_image, gen, Algebra.map_top]
  let lift := (Subalgebra.equivOfEq _ _ gen_map).trans
    (AlgEquiv.ofInjective g inj).symm
  have slopes : IntermediateField.adjoin k (Set.range a) = ⊤ :=
    subtypeSlopes_generate k (fun j => v j / v o)
  have one : a o = 1 := Subtype.ext (div_self nz)
  obtain ⟨E⟩ := normalizedChart_coneIso (k := k) (A := A) (B := B) (K := ↥K) (L := L) a o one slopes (e.trans lift)
  let φ := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
  have triangle : φ.hom ≫ coneProjection k a =
      Spec.map (CommRingCat.ofHom (algebraMap k B)) := by
    change Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (normalConeRing k a))) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext E.commutes))
  letI : Smooth (φ.hom ≫ coneProjection k a) := triangle.symm ▸ inferInstance
  letI : Smooth (coneProjection k a) := (MorphismProperty.cancel_left_of_respectsIso
    @Smooth φ.hom _).mp inferInstance
  have d := IsHomeomorph.topologicalKrullDim_eq _ φ.hom.homeomorph.isHomeomorph
  have lin : LinearIndependent k a := by
    let f := ((LinearMap.mulRight k (v o)).comp (directionField k v o).val.toLinearMap)
    apply LinearIndependent.of_comp f
    have eq : f ∘ a = v := funext fun j => div_mul_cancel₀ (v j) nz
    exact eq.symm ▸ v_ind
  exact (Nat.not_le_of_gt excess) (slopeCount_le_of_smooth k a lin (d.symm.trans dim))

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory Opposite

universe u
namespace FanoThreefolds.PanelE

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 700000 in
/-- In the actual common function field of a finite degree-one map from a
smooth variety, independent affine coordinates cannot lose transcendence degree
under projection if there are more of them than the source dimension. -/
theorem degreeOneFiniteImage_directionDimension
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [Smooth (f ≫ p)]
    (deg : degreeOver f = 1) (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U]
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m) :
    let b := (projectionChartCoefficients p U).hom
    let a := (dominantFunctionFieldMap f).comp (Y.germToFunctionField U).hom
    letI := b.toAlgebra
    letI := (a.comp b).toAlgebra
    Algebra.adjoin k (Set.range x) = ⊤ → LinearIndependent k x →
      ¬ Algebra.trdeg k (directionField k (fun j => a (x j)) o) < Algebra.trdeg k X.functionField := by
  intro b a
  let V := f ⁻¹ᵁ U
  let A : Type u := Γ(Y,U)
  let B : Type u := Γ(X,V)
  let L : Type u := X.functionField
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let y := Classical.choice hu
  obtain ⟨z,hz⟩ := f.surjective y.1
  have mem : z ∈ V := by change f z ∈ U; rw [hz]; exact y.2
  letI : Nonempty V := ⟨⟨z,mem⟩⟩
  letI : IsDomain A := IsIntegral.component_integral U
  letI : IsDomain B := IsIntegral.component_integral V
  letI : Algebra k A := b.toAlgebra
  letI : Algebra A L := a.toAlgebra
  letI : Algebra k L := (a.comp b).toAlgebra
  letI : Algebra A B := (f.app U).hom.toAlgebra
  letI : Algebra k B := ((f.app U).hom.comp b).toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq' rfl
  letI : IsScalarTower k A L := .of_algebraMap_eq' rfl
  letI : IsScalarTower A B L := .of_algebraMap_eq fun r => by
    change dominantFunctionFieldMap f ((Y.germToFunctionField U).hom r) =
      (X.germToFunctionField V).hom ((f.app U).hom r)
    simpa only [V,Scheme.Hom.appLE_eq_app] using
      dominantFunctionFieldMap_germToFunctionField_of_mem f z U mem V mem le_rfl r
  letI : IsFractionRing A L := degreeOneChart_fractionField f deg U aff
  let hV : IsAffineOpen V := aff.preimage f
  letI : IsFractionRing B L := functionField_isFractionRing_of_isAffineOpen X V hV
  letI : IsNormal X := isNormal_of_isRegular X (isRegular_of_smooth_over_field (f ≫ p))
  letI : IsIntegrallyClosed B :=
    (isNormal_iff_forall_affineOpen_normal X).mp inferInstance ⟨V,hV⟩ inferInstance
  letI : Algebra.IsIntegral A B := ⟨(f.finite_app U aff).to_isIntegral⟩
  let g : Spec (.of B) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k B))
  have tri : hV.isoSpec.hom ≫ g = V.ι ≫ f ≫ p := by
    change V.toSpecΓ ≫ Spec.map (projectionChartCoefficients p U ≫ f.app U) = _
    rw [Spec.map_comp,Scheme.Opens.toSpecΓ_naturality_assoc,projectionChartCoefficients_over,
      ←Category.assoc,morphismRestrict_ι,Category.assoc]
  letI : Smooth (hV.isoSpec.hom ≫ g) := tri.symm ▸ inferInstanceAs (Smooth (V.ι ≫ f ≫ p))
  letI : Smooth g := (MorphismProperty.cancel_left_of_respectsIso @Smooth hV.isoSpec.hom g).mp inferInstance
  have dv := topologicalKrullDim_eq_of_isOpen k X (f ≫ p) (V : Set X) V.isOpen ⟨z,mem⟩
  have db : topologicalKrullDim (Spec (.of B)) = (n : WithBot ℕ∞) :=
    (IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph).symm.trans
      (dv.symm.trans dim)
  intro generates independent
  exact smoothBirationalChart_no_directionDrop (B := B) (L := L) db x generates independent o more

end FanoThreefolds.PanelE
end
