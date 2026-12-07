import FanoThreefolds.QuadricsResidualComponents

/-! Integral components and full Cartier divisors of ample degree one. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u

namespace FanoThreefolds.DegreeOneResume

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

/-- A component generic point of a Cartier divisor on an integral finite-type
scheme has an actual reduced integral closure of dimension one less. -/
theorem cartierComponentAtGeneric {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsIntegral Y]
    (d : ℕ) (hd : topologicalKrullDim Y = ((d+1 : ℕ) : WithBot ℕ∞))
    (D : Y.IdealSheafData) (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (η : genericPoints D.subscheme) :
    ∃ P : Y.IdealSheafData, IsIntegral P.subscheme ∧
      topologicalKrullDim P.subscheme = (d : WithBot ℕ∞) ∧
      (P.support : Set Y) ⊆ D.support ∧
      IsGenericPoint (D.subschemeι η.1) (P.support : Set Y) := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  let y := D.subschemeι η.1
  let P := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({y} : Set Y))
  have supp : (P.support : Set Y) = closure ({y} : Set Y) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  let : IsReduced P.subscheme := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  let : IrreducibleSpace P.subscheme :=
    Subtype.irreducibleSpace (isIrreducible_singleton (x := y)).closure
  have localDim : ringKrullDim (Y.presheaf.stalk y) = 1 :=
    ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor D cartier η.1
      ⟨genericPoints.component η, genericPoints.isGenericPoint η⟩
  have formula := topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k Y f y
  rw [← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y f y,hd,
    ← topologicalKrullDim_closure_singleton_eq_trdeg k Y f y,localDim] at formula
  refine ⟨P,isIntegral_of_irreducibleSpace_of_isReduced _,?_,?_,?_⟩
  · change topologicalKrullDim (closure ({y} : Set Y)) = (d : WithBot ℕ∞)
    apply ENat.WithBot.add_one_cancel.mp
    simpa only [Nat.cast_add,Nat.cast_one] using formula.symm
  · rw [supp]
    apply closure_minimal (Set.singleton_subset_iff.mpr ?_) D.support.isClosed
    rw [← D.range_subschemeι]
    exact Set.mem_range_self η.1
  · rw [supp]
    rfl

/-- Every point of a Cartier divisor lies on one of these actual top-dimensional
integral closures. This is the dimension-parametric version of the accepted
threefold `exists_member_surface_through`. -/
theorem cartierComponentThrough {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsIntegral Y]
    (d : ℕ) (hd : topologicalKrullDim Y = ((d+1 : ℕ) : WithBot ℕ∞))
    (D : Y.IdealSheafData) (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D)
    (x : Y) (hx : x ∈ D.support) :
    ∃ P : Y.IdealSheafData, IsIntegral P.subscheme ∧
      topologicalKrullDim P.subscheme = (d : WithBot ℕ∞) ∧
      x ∈ P.support ∧ (P.support : Set Y) ⊆ D.support := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨z,rfl⟩ : x ∈ Set.range D.subschemeι := D.range_subschemeι ▸ hx
  let C : irreducibleComponents D.subscheme :=
    ⟨irreducibleComponent z,irreducibleComponent_mem_irreducibleComponents z⟩
  let η := genericPoints.ofComponent C
  obtain ⟨P,hP,dimP,subP,hgen⟩ := cartierComponentAtGeneric f d hd D cartier η
  have spec : D.subschemeι η.1 ⤳ D.subschemeι z := Specializes.map
    ((genericPoints.isGenericPoint_ofComponent C).specializes
      (show z ∈ C.1 from mem_irreducibleComponent)) D.subschemeι.continuous
  exact ⟨P,hP,dimP,spec.mem_closed P.support.isClosed hgen.mem,subP⟩

/-- An ample degree-one Cartier divisor in an integral Cohen--Macaulay proper
scheme is integral on its entire scheme structure. The degree is the actual
pinned numerical intersection, including all generic lengths. -/
theorem cartierIntegralOfDegreeOne {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] [IsIntegral Y]
    (d : ℕ) (hd : topologicalKrullDim Y = ((d+1 : ℕ) : WithBot ℕ∞))
    (D : Y.IdealSheafData) (cartier : Stacks.Divisors.IsEffectiveCartierDivisor D)
    [Nonempty D.subscheme] (L : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L]
    (ample : Scheme.Modules.IsAmple Y L) (cm : IsCohenMacaulay Y)
    (dimD : topologicalKrullDim D.subscheme = (d : WithBot ℕ∞))
    (degreeOne : selfIntersectionNumber k f D.subschemeι d dimD.le L = 1) :
    IsIntegral D.subscheme := by
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have pure (W : irreducibleComponents D.subscheme) :
      topologicalKrullDim W.val = (d : WithBot ℕ∞) :=
    fixedCartier_componentDimension f d (fun y =>
      (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k Y f y).symm.trans hd)
      D cartier W
  refine integral_of_positive_component_intersections_of_intersection_one f D.subschemeι
    (cartierCutCohenMacaulay D cartier cm) d dimD pure (fun _ => L) ?_ degreeOne
  intro W
  have supportEq := Stacks.Chow.supp_pushforwardStructureSheaf D.subschemeι
  have componentDim := W.property.2.2.trans
    ((congrArg (fun S : Set Y => topologicalKrullDim S) supportEq).trans
      ((topologicalKrullDim_range_eq D.subschemeι).trans dimD))
  exact selfIntersectionNumber_pos k f W.val.subschemeι d componentDim L ample

end FanoThreefolds.DegreeOneResume
