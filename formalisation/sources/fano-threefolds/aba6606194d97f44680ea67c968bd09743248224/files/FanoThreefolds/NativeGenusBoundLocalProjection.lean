import FanoThreefolds.NativeGenusBoundVertexJets
import FanoThreefolds.NativeGenusBoundChartJets
import FanoThreefolds.PanelEMarkedProjection

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 700000 in
private theorem finiteImage_vertex
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsNormal X]
    [LocallyOfFiniteType (f ≫ p)]
    (deg : degreeOver f = 1) (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U]
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m)
    (mark : U) (closed : IsClosed ({mark.1} : Set Y))
    (hx : ∀ i, x i ∈ (aff.primeIdealOf mark).asIdeal)
    (reg : ∀ a : X, f a = mark.1 → IsRegularLocalRing (X.presheaf.stalk a)) :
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
  letI : IsIntegrallyClosed B :=
    (isNormal_iff_forall_affineOpen_normal X).mp inferInstance ⟨V,hV⟩ inferInstance
  letI : Algebra.IsIntegral A B := ⟨(f.finite_app U aff).to_isIntegral⟩
  intro generates independent
  exact regular_vertex_no_drop (k := k) (A := A) (B := B) (L := L) x generates independent o more
    (chart_jets (f ≫ p) dim f U aff (fun _ => rfl) x generates mark closed hx reg)

set_option maxHeartbeats 700000 in
private theorem directionField_vertex
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsNormal X]
    [LocallyOfFiniteType (f ≫ q)]
    (deg : degreeOver f = 1) (U : Y.Opens) (aff : IsAffineOpen U) [Nonempty U]
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m)
    (mark : U) (closed : IsClosed ({mark.1} : Set Y))
    (hx : ∀ i, x i ∈ (aff.primeIdealOf mark).asIdeal)
    (reg : ∀ a : X, f a = mark.1 → IsRegularLocalRing (X.presheaf.stalk a)) :
    letI := (projectionChartCoefficients q U).hom.toAlgebra
    letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
    Algebra.adjoin k (Set.range x) = ⊤ → LinearIndependent k x →
      (Cardinal.toENat (Algebra.trdeg k (directionField k
        (fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t))) o)) : WithBot ℕ∞) =
        topologicalKrullDim X := by
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
  have h := finiteImage_vertex q f deg U aff dim x o more mark closed hx reg
  dsimp only at h
  rw [projected_chart_coefficients_eq q f U] at h
  intro span ind
  let D := directionField k (fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t))) o
  have equal : Algebra.trdeg k D = Algebra.trdeg k X.functionField :=
    le_antisymm (trdeg_le_of_injective D.val D.val.injective) (le_of_not_gt (h span ind))
  exact (congrArg (fun d : Cardinal.{u} => (d.toENat : WithBot ℕ∞)) equal).trans
    (dimension_eq_functionField_trdeg (f ≫ q)).symm

set_option maxHeartbeats 700000 in
private theorem directionField_dominant_vertex
    {k : Type u} [Field k] [IsAlgClosed k] {X Y V : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral V]
    (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsNormal X]
    [LocallyOfFiniteType (f ≫ q)]
    (deg : degreeOver f = 1) (g : V ⟶ Y) [IsDominant g] (s : V ⟶ Spec (.of k)) (triangle : g ≫ q = s)
    (U : Y.Opens) (aff : IsAffineOpen U) [hu : Nonempty U]
    (W : V.Opens) [Nonempty W] (overU : W ≤ g ⁻¹ᵁ U)
    {n m : ℕ} (dim : topologicalKrullDim X = (n : WithBot ℕ∞))
    (x : Fin m → Γ(Y,U)) (o : Fin m) (more : n < m)
    (mark : U) (closed : IsClosed ({mark.1} : Set Y))
    (hx : ∀ i, x i ∈ (aff.primeIdealOf mark).asIdeal)
    (reg : ∀ a : X, f a = mark.1 → IsRegularLocalRing (X.presheaf.stalk a)) :
    letI := (projectionChartCoefficients q U).hom.toAlgebra
    letI := (projectedGenericCoefficients s).toAlgebra
    Algebra.adjoin k (Set.range x) = ⊤ → LinearIndependent k x →
      (Cardinal.toENat (Algebra.trdeg k (directionField k
        (fun t => V.germToFunctionField W (g.appLE U W overU (x t))) o)) : WithBot ℕ∞) =
        topologicalKrullDim X := by
  classical
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients q).toAlgebra
  letI := (projectedGenericCoefficients (f ≫ q)).toAlgebra
  letI := (projectedGenericCoefficients s).toAlgebra
  let A := f ⁻¹ᵁ U
  letI : Surjective f := surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let y := Classical.choice hu
  obtain ⟨z,hz⟩ := f.surjective y.1
  have mem : z ∈ A := by change f z ∈ U; rw [hz]; exact y.2
  letI : Nonempty A := ⟨⟨z,mem⟩⟩
  have eq : (fun t => X.germToFunctionField A (f.appLE U A le_rfl (x t))) =
      fun t => dominantFunctionFieldMap f (Y.germToFunctionField U (x t)) := by
    funext t
    exact (dominantFunctionFieldMap_germToFunctionField_of_mem f z U mem A mem le_rfl (x t)).symm
  have toX := projected_direction_trdeg_pullback q (f ≫ q) f rfl U A le_rfl x o
  rw [eq] at toX
  have toV := projected_direction_trdeg_pullback q s g triangle U W overU x o
  intro span ind
  exact (congrArg (fun d : Cardinal.{u} => (d.toENat : WithBot ℕ∞)) (toV.symm.trans toX)).trans
    (directionField_vertex q f deg U aff dim x o more mark closed hx reg span ind)

open Stacks.ProjectiveChart Stacks.ProjectiveFromSections
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule morphismOfGeneratingSections)
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Threefold.Bridges

attribute [local instance] globalSectionsModule MvPolynomial.gradedAlgebra

set_option maxHeartbeats 900000 in
/-- For a marked projection it suffices that the normalization is regular
over the centre. Its singularities elsewhere do not enter the jet test. -/
theorem centered_dimension_of_regular_fibre
    {k : Type u} [Field k] [IsAlgClosed k] {X Y T : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral T] [T.Over (Spec (.of k))]
    {n m : ℕ} (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k (m+1))) [IsClosedImmersion i]
    (nd : Function.Injective (pullbackSectionTop i (twistingSheaf (polyGrading k (m+1)) 1)))
    (f : X ⟶ Y) [IsDominant f] [IsFinite f] [IsNormal X]
    [LocallyOfFiniteType (f ≫ i ≫ projToSpecCoeff k (m+1))]
    (degree : degreeOver f = 1) (dimension : topologicalKrullDim X = (n : WithBot ℕ∞)) (more : n < m+1)
    (g : T ⟶ Y) [IsDominant g] (overT : g ≫ i ≫ projToSpecCoeff k (m+1) = T ↘ Spec (.of k))
    (y : Spec (.of k) ⟶ Y) (overY : y ≫ i ≫ projToSpecCoeff k (m+1) = 𝟙 _)
    (closed : IsClosed ({y (IsLocalRing.closedPoint k)} : Set Y))
    (reg : ∀ a : X, f a = y (IsLocalRing.closedPoint k) → IsRegularLocalRing (X.presheaf.stalk a))
    (j : Fin (m+1+1)) (inside : ⊤ ≤ y ⁻¹ᵁ subschemeChart i j)
    (L : T.Modules) [Stacks.Ample.IsInvertibleModule T L]
    (pol : (Scheme.Modules.pullback (g ≫ i)).obj (twistingSheaf (polyGrading k (m+1)) 1) ≅ L) :
    let c := imageCoordinateValues i j y inside
    let s : Fin (m+1) → Γ(L,⊤) := fun t => pol.hom.app ⊤ (centeredHyperplaneSections (g ≫ i) j c t)
    ∀ free : ⨆ a : Fin (m+1) → k, nonvanishingOpen T L (systemSection s a) = ⊤,
      topologicalKrullDim X ≤ topologicalKrullDim (closure (Set.range
        (morphismOfGeneratingSections k (Fin (m+1) → k) L (systemSection s) free))) := by
  classical
  intro c s free
  let q := i ≫ projToSpecCoeff k (m+1)
  let U := subschemeChart i j
  let x := centeredImageCoords i j c
  letI : Nonempty U := ⟨⟨y (IsLocalRing.closedPoint k),inside (show IsLocalRing.closedPoint k ∈ ⊤ from trivial)⟩⟩
  letI := (projectionChartCoefficients q U).hom.toAlgebra
  letI := (projectedGenericCoefficients (T ↘ Spec (.of k))).toAlgebra
  obtain ⟨van,spans,ind⟩ := rationalPoint_centeredChartCoordinates i nd y overY j inside
  let o : Fin (m+1) := 0
  obtain ⟨den,ratios⟩ := centeredHyperplaneSections_generic_ratio g i j c L pol o (ind.ne_zero o)
  letI : Nonempty (nvCover s o) := den
  let W := g ⁻¹ᵁ U
  have hη : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).mem_open_set_iff U.isOpen).mpr (by simpa using (inferInstance : Nonempty U))
  have imageη : g (genericPoint T) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  have hW : genericPoint T ∈ W := by change g (genericPoint T) ∈ U; rwa [imageη]
  letI : Nonempty W := ⟨⟨_,hW⟩⟩
  have aff : IsAffineOpen U := (isAffineOpen_subschemeChart i j)
  let mark : U := ⟨y (IsLocalRing.closedPoint k),inside (show IsLocalRing.closedPoint k ∈ ⊤ from trivial)⟩
  have hx : ∀ a, x a ∈ (aff.primeIdealOf mark).asIdeal :=
    fun a => chart_coordinate_mem U aff y inside (x a) (van a)
  have full := directionField_dominant_vertex q f degree g _ overT U aff
    W le_rfl dimension x o more mark closed hx reg spans ind
  have eq (t) := dominantFunctionFieldMap_germToFunctionField_of_mem g (genericPoint T) U hW W hW le_rfl (x t)
  have actual : (fun t => T.germToFunctionField W (g.appLE U W le_rfl (x t)) /
      T.germToFunctionField W (g.appLE U W le_rfl (x o))) =
      (fun t => T.germToFunctionField (nvCover s o) (ratio s o t)) := by
    funext t
    rw [← eq t,← eq o]
    exact (ratios t).symm
  change (Cardinal.toENat (Algebra.trdeg k (IntermediateField.adjoin k
    (Set.range fun t => T.germToFunctionField W (g.appLE U W le_rfl (x t)) /
      T.germToFunctionField W (g.appLE U W le_rfl (x o))))) : WithBot ℕ∞) = topologicalKrullDim X at full
  rw [actual] at full
  exact full.ge.trans (projected_tuple_ratios_trdeg_le_image L s free o)

end FanoThreefolds.PanelE.GenusBound.Point
