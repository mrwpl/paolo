import FanoThreefolds.GenerationSectionCurves
import StacksFrontier.AlgebraicGeometry.Chow.RelativeEffectiveCartierDivisorDimension
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.Dimension
import StacksFrontier.AlgebraicGeometry.Picard.SmoothCurveLocalDimension
import StacksFrontier.AlgebraicGeometry.Spaces.FlatFieldCover
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteFibre

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE

/-- Removing closed points from a positive pure-dimensional S₁ scheme of finite
type over a field detects integrality. The complement need not be reduced. -/
theorem integral_of_integral_open_of_closed_complement
    {k : Type u} [Field k] {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (p : Z ⟶ Spec (.of k)) [LocallyOfFiniteType p] (n : ℕ)
    (dim : RelativeDimension p (n + 1)) (s1 : HasPropertySk Z 1)
    (U : Z.Opens) (closedOutside : ∀ z : Z, z ∉ U → IsClosed ({z} : Set Z))
    [IsIntegral U.toScheme] : IsIntegral Z := by
  letI : IsLocallyNoetherian U.toScheme := LocallyOfFiniteType.isLocallyNoetherian U.ι
  have contains : genericPoints Z ⊆ (U : Set Z) := by
    intro z hz
    by_contra outside
    have cd := (topologicalKrullDimAt_eq_ringKrullDim_stalk_of_closed_point
      p z (closedOutside z outside)).symm.trans
      ((topologicalKrullDimAt_eq_fiber_of_subsingleton p z).trans
        ((relativeDimension_iff_forall_topologicalKrullDimAt p (n + 1)).mp dim z))
    have zero := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints Z z).2 hz
    rw [zero] at cd
    have h : 0 = n + 1 := by exact_mod_cast cd
    omega
  have full : closure (U : Set Z) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoints.closure (α := Z)]
    exact closure_mono contains
  letI : IrreducibleSpace Z := (irreducibleSpace_def Z).2 (by
    change IsIrreducible (Set.univ : Set Z)
    rw [← full]
    apply IsIrreducible.closure
    rw [← Scheme.Opens.range_ι U,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U.toScheme).image U.ι U.ι.continuous.continuousOn)
  letI : IsReduced Z := (isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero Z).2
    ⟨s1, by
      intro z hz
      have zero : ringKrullDim (Z.presheaf.stalk z) = 0 :=
        le_antisymm hz ringKrullDim_nonneg_of_nontrivial
      let x : U.toScheme := ⟨z, contains ((ringKrullDim_stalk_eq_zero_iff_mem_genericPoints Z z).1 zero)⟩
      let e := (U.stalkIso x).commRingCatIsoToRingEquiv
      have source : ringKrullDim (Z.presheaf.stalk (U.ι x)) ≤ 0 := hz
      have localDim : ringKrullDim (U.toScheme.presheaf.stalk x) ≤ 0 := by
        rw [ringKrullDim_eq_of_ringEquiv e]
        exact source
      letI : IsRegularLocalRing (U.toScheme.presheaf.stalk x) :=
        ((isReduced_iff_hasPropertyS1_and_isRegularInCodimension_zero U.toScheme).1
          (isReduced_of_isIntegral U.toScheme)).2 x localDim
      exact IsRegularLocalRing.of_ringEquiv e⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A first or second effective Cartier cut is integral on the original scheme
as soon as its part away from a closed-point base set is integral. -/
theorem cartier_integral_of_integral_open
    {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (n : ℕ)
    (dim : RelativeDimension p ((n + 1) + 1)) (cm : IsCohenMacaulay X)
    (D : X.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (U : D.subscheme.Opens)
    (closedOutside : ∀ z : D.subscheme, z ∉ U → IsClosed ({z} : Set D.subscheme))
    [IsIntegral U.toScheme] : IsIntegral D.subscheme := by
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have d := relativeDimension_of_isRelativeEffectiveCartierDivisor p (n + 1) dim D
    ⟨hD, flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((D.subschemeι ≫ p) x))⟩
  exact integral_of_integral_open_of_closed_complement (D.subschemeι ≫ p) n d
    ((isCohenMacaulay_iff_forall_hasPropertySk D.subscheme).1
      (cartierCutCohenMacaulay D hD cm) 1) U closedOutside

/-- In particular this applies to the actual two successive Cartier members
on a smooth threefold, regardless of any singularities above a closed base point. -/
theorem projected_regularPair_integral_of_integral_open
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p]
    (dim : RelativeDimension p 3)
    (D : X.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (C : D.subscheme.IdealSheafData) (hC : Stacks.Divisors.IsEffectiveCartierDivisor C)
    (U : C.subscheme.Opens)
    (closedOutside : ∀ z : C.subscheme, z ∉ U → IsClosed ({z} : Set C.subscheme))
    [IsIntegral U.toScheme] : IsIntegral C.subscheme := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have d := relativeDimension_of_isRelativeEffectiveCartierDivisor p 2 dim D
    ⟨hD, flat_of_isField_stalk _ (fun x => isField_stalk_Spec_field k ((D.subschemeι ≫ p) x))⟩
  exact cartier_integral_of_integral_open (D.subschemeι ≫ p) 0 d
    (cartierCutCohenMacaulay D hD (isCohenMacaulay_of_isRegular (isRegular_of_smooth_over_field p)))
    C hC U closedOutside

end FanoThreefolds.PanelE
end

section
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace FanoThreefolds.PanelE

/-- Every point of a finite scheme fibre above a closed point is closed in the
source. This uses discreteness of the scheme fibre, including ramified fibres. -/
theorem projected_point_closed_in_finite_fiber {X Y : Scheme.{u}}
    (f : X ⟶ Y) [IsFinite f] (y : Y) (closed : IsClosed ({y} : Set Y))
    (x : X) (hx : f x = y) : IsClosed ({x} : Set X) := by
  letI : LocallyQuasiFinite f := AlgebraicGeometry.instLocallyQuasiFiniteOfIsFinite f
  exact isClosed_of_subset_discrete_closed (Set.singleton_subset_iff.mpr
    (show x ∈ f ⁻¹' ({y} : Set Y) from hx))
    (f.isDiscrete_preimage_singleton y) (closed.preimage f.continuous)

/-- The intersection of two regular hyperplanes on the source of a finite
morphism is integral whenever its restriction to the complement of the specified
finite fibre is integral. The source can be ramified over the specified point. -/
theorem projected_regularPair_integral_away_fiber
    {k : Type u} [Field k] {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [Smooth p]
    (dim : RelativeDimension p 3)
    (D : X.IdealSheafData) (hD : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (C : D.subscheme.IdealSheafData) (hC : Stacks.Divisors.IsEffectiveCartierDivisor C)
    (f : X ⟶ Y) [IsFinite f] (y : Y) (hy : IsClosed ({y} : Set Y))
    (U : C.subscheme.Opens)
    (overFiber : ∀ z : C.subscheme, z ∉ U → f (D.subschemeι (C.subschemeι z)) = y)
    [IsIntegral U.toScheme] : IsIntegral C.subscheme :=
  projected_regularPair_integral_of_integral_open p dim D hD C hC U fun z hz =>
    projected_point_closed_in_finite_fiber (C.subschemeι ≫ D.subschemeι ≫ f)
      y hy z (overFiber z hz)

end FanoThreefolds.PanelE
end
