import FanoThreefolds.PanelEResidualTransverseStalk
import FanoThreefolds.PanelEResidualClosedPoints
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg
import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.JTwoStandardClasses

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u
namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible

/-- A double zero of a Cartier divisor on a regular variety remains double at
every specialization. Regularity of its hypersurface is open, including at
points that are not closed. -/
theorem cartier_double_germ_specializes {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (ambient : IsRegular X)
    (D : X.IdealSheafData) (cart : Stacks.Divisors.IsEffectiveCartierDivisor D)
    {x y : X} (q : x ⤳ y)
    (order : AlgebraicGeometry.IdealSheafData.stalk D x ≤ maximalIdeal (X.presheaf.stalk x) ^ 2) :
    AlgebraicGeometry.IdealSheafData.stalk D y ≤ maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  have inside : x ∈ D.support := by
    by_contra outside
    have top := (AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support D x).mpr outside
    have h := order.trans (Ideal.pow_le_self two_ne_zero)
    rw [top] at h
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.mp h)
  have below : y ∈ D.support :=
    (closure_minimal (Set.singleton_subset_iff.mpr inside) D.support.isClosed)
      (specializes_iff_mem_closure.mp q)
  let x' : D.subscheme := ⟨x, inside⟩
  let y' : D.subscheme := ⟨y, below⟩
  have within : x' ⤳ y' := (subtype_specializes_iff x' y').2 q
  letI : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian (D.subschemeι ≫ s)
  have opened : IsOpen (regularLocus D.subscheme) :=
    (Scheme.isJ2_of_locallyOfFiniteType_over_field k (D.subschemeι ≫ s)).isOpen_regularLocus (𝟙 D.subscheme)
  by_contra jet
  have regularY : IsRegularLocalRing (D.subscheme.presheaf.stalk y') :=
    (cartierMember_regularStalk_iff_firstJet ambient D cart y').2 jet
  have regularX : x' ∈ regularLocus D.subscheme := within.mem_open opened regularY
  exact (cartierMember_regularStalk_iff_firstJet ambient D cart x').1 regularX order

/-- At the generic point of an integral curve in a threefold the ambient local
ring has dimension two, without any smoothness assumption on the curve. -/
theorem curve_generic_stalk_dimension_two {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (dim : topologicalKrullDim X = 3)
    (B : X.IdealSheafData) [IsIntegral B.subscheme] (curve : topologicalKrullDim B.subscheme = 1) :
    ringKrullDim (X.presheaf.stalk (B.subschemeι (genericPoint B.subscheme))) = 2 := by
  let q := B.subschemeι (genericPoint B.subscheme)
  have gen : IsGenericPoint q (Set.range B.subschemeι.base) := by
    simpa only [Set.image_univ,B.subschemeι.isClosedEmbedding.isClosed_range.closure_eq] using
      (genericPoint_spec B.subscheme).image B.subschemeι.continuous
  have eq := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X s q
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X s q,dim,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k X s q,gen.def,topologicalKrullDim_range_eq B.subschemeι,curve] at eq
  exact (ENat.WithBot.natCast_add_cancel (c := 1)).mp
    (show (1 : WithBot ℕ∞) + _ = 1 + 2 from eq.symm)

/-- If two generators do not suffice at the generic point of a curve, every
original section vanishes to order at least two at every point of that curve. -/
theorem completeBase_double_along_curve_of_bad_generic {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (ambient : IsRegular X)
    (dim : topologicalKrullDim X = 3) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (B : X.IdealSheafData) [IsIntegral B.subscheme] (curve : topologicalKrullDim B.subscheme = 1)
    (bad : let q := B.subschemeι (genericPoint B.subscheme)
           ¬ ∃ a b : X.presheaf.stalk q,
             AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) q = Ideal.span {a,b}) :
    ∀ x ∈ B.support, ∀ t : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A t) x ≤
      maximalIdeal (X.presheaf.stalk x) ^ 2 := by
  classical
  let q := B.subschemeι (genericPoint B.subscheme)
  let R := X.presheaf.stalk q
  let J := AlgebraicGeometry.IdealSheafData.stalk (fixedCompleteBaseIdeal A) q
  letI : IsRegularLocalRing R := ambient.isRegularLocalRing_stalk q
  have proper : J ≠ ⊤ := by
    intro full
    apply bad
    refine ⟨1,1,?_⟩
    change J = Ideal.span {(1 : R),1}
    simp [full]
  have double : J ≤ maximalIdeal R ^ 2 := by
    by_contra jet
    obtain ⟨a,b,_,pair⟩ := twoGenerated_of_order_one_at_codimension_two
      (curve_generic_stalk_dimension_two s dim B curve).le J proper jet
    exact bad ⟨a,b,pair⟩
  intro x hx t
  by_cases zero : t = 0
  · rw [zero,zeroScheme_zero,AlgebraicGeometry.IdealSheafData.stalk]
    refine iSup_le fun U => iSup_le fun hxU => ?_
    change (⊥ : Ideal Γ(X,U.1)).map (X.presheaf.germ U.1 x hxU).hom ≤ _
    rw [Ideal.map_bot]
    exact bot_le
  let y : B.subscheme := ⟨x,hx⟩
  have qx : q ⤳ x := (genericPoint_specializes y).map B.subschemeι.continuous
  have included : zeroScheme X A t ≤ fixedCompleteBaseIdeal A :=
    le_iSup (fun a : Γ(A,⊤) => zeroScheme X A a) t
  exact cartier_double_germ_specializes s ambient _ (isEffectiveCartierDivisor_zeroScheme_of_ne_zero A t zero)
    qx ((AlgebraicGeometry.IdealSheafData.stalk_mono included q).trans double)

end FanoThreefolds.PanelE
