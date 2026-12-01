import StacksFrontier.AlgebraicGeometry.IrreducibleDevissage.IntegralSupport
import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Negativity.ContractedCurve
import Negativity.SurfaceExceptionalCurvePointCodim

/-!
An irreducible closed one-dimensional subset of a scheme has an integral
reduced induced subscheme of Krull dimension one. This uses only the
topology of the closed immersion and the specialization order on schemes.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Negativity

universe u

theorem reducedInducedCurve_isIntegral_and_dimension_one
    {T : Scheme.{u}} (Z : IrreducibleCloseds T)
    (hdim : topologicalKrullDim (Z : Set T) = 1) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (⟨(Z : Set T), Z.isClosed'⟩ : Closeds T)).subscheme ∧
      Order.krullDim
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(Z : Set T), Z.isClosed'⟩ : Closeds T)).subscheme = 1 := by
  let Zc : Closeds T := ⟨(Z : Set T), Z.isClosed'⟩
  let C := (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme
  have hIntegral : IsIntegral C :=
    Stacks.AlgebraicGeometry.IrreducibleDevissage.isIntegral_subscheme_vanishingIdeal_of_isIrreducible
      Zc Z.isIrreducible'
  let e : C ≃ₜ (Z : Set T) :=
    (IsPreimmersion.isEmbedding
      (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι).toHomeomorph.trans
      (Homeomorph.setCongr
        (Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Zc))
  have hdimC : topologicalKrullDim C = 1 :=
    (e.isHomeomorph.topologicalKrullDim_eq).trans hdim
  have hdimOrder : Order.krullDim C = topologicalKrullDim C := by
    rw [topologicalKrullDim]
    exact Order.krullDim_eq_of_orderIso
      (irreducibleSetEquivPoints (α := C)).symm
  exact ⟨hIntegral, hdimOrder.trans hdimC⟩

theorem reducedInducedCurve_isProper
    {T B : Scheme.{u}} (g : T ⟶ B) [IsProper g]
    (Z : IrreducibleCloseds T) :
    IsProper
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨(Z : Set T), Z.isClosed'⟩ : Closeds T)).subschemeι ≫ g) := by
  infer_instance

theorem irreducibleClosed_genericPoint_avoids_closed
    {T : Scheme.{u}} (Z : IrreducibleCloseds T)
    (S : Set T) (hS : IsClosed S)
    {q : T} (hqZ : q ∈ (Z : Set T)) (hqout : q ∉ S) :
    Z.isIrreducible'.genericPoint ∉ S := by
  intro hηS
  have hZS : (Z : Set T) ⊆ S := by
    change Z.carrier ⊆ S
    rw [← Z.isIrreducible'.closure_genericPoint Z.isClosed']
    exact closure_minimal (Set.singleton_subset_iff.mpr hηS) hS
  exact hqout (hZS hqZ)

theorem reducedInducedCurve_asContractedCurve
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (x : X)
    (Z : IrreducibleCloseds (f.fiber x))
    (hdim : topologicalKrullDim (Z : Set (f.fiber x)) = 1) :
    ∃ C : ContractedCurve f,
      ∃ j : C.C ⟶ f.fiber x,
        C.x = x ∧ C.i = j ≫ f.fiberι x ∧
        Set.range j.base = (Z : Set (f.fiber x)) := by
  let Zc : Closeds (f.fiber x) := ⟨(Z : Set (f.fiber x)), Z.isClosed'⟩
  let C' := (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme
  let j : C' ⟶ f.fiber x :=
    (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι
  have hproperFiber : IsProper (f.fiberToSpecResidueField x) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact IsProper.isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f (X.fromSpecResidueField x)) inferInstance
  obtain ⟨hIntegral, hDim⟩ :=
    reducedInducedCurve_isIntegral_and_dimension_one Z hdim
  let C : ContractedCurve f := {
    x := x
    C := C'
    i := j ≫ f.fiberι x
    sC := j ≫ f.fiberToSpecResidueField x
    integral := hIntegral
    dimension_one := hDim
    proper := by infer_instance
    overFiber := by
      simp only [Category.assoc, f.fiber_fac]
  }
  exact ⟨C, j, rfl, rfl,
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal Zc⟩

theorem reducedInducedCurve_crosses_closed_support
    {Y X : Scheme.{u}} (f : Y ⟶ X) [IsProper f] (x : X)
    (Z : IrreducibleCloseds (f.fiber x))
    (hdim : topologicalKrullDim (Z : Set (f.fiber x)) = 1)
    (S : Set (f.fiber x)) (hS : IsClosed S)
    {p q : f.fiber x} (hpZ : p ∈ (Z : Set (f.fiber x))) (hpS : p ∈ S)
    (hqZ : q ∈ (Z : Set (f.fiber x))) (hqS : q ∉ S) :
    ∃ C : ContractedCurve f,
      ∃ j : C.C ⟶ f.fiber x,
        C.x = x ∧ C.i = j ≫ f.fiberι x ∧
        j.base (genericPoint C.C) ∉ S ∧
        ∃ c : C.C, Order.coheight c = 1 ∧ j.base c ∈ S := by
  obtain ⟨C, j, hCx, hij, hrange⟩ :=
    reducedInducedCurve_asContractedCurve f x Z hdim
  letI : IsIntegral C.C := C.integral
  have hpRange : p ∈ Set.range j.base := by rwa [hrange]
  have hqRange : q ∈ Set.range j.base := by rwa [hrange]
  obtain ⟨cp, hcp⟩ := hpRange
  obtain ⟨cq, hcq⟩ := hqRange
  have hgenAvoid : j.base (genericPoint C.C) ∉ S := by
    intro hgenS
    have hpreclosed : IsClosed (j.base ⁻¹' S) := hS.preimage j.continuous
    have hsub : (Set.univ : Set C.C) ⊆ j.base ⁻¹' S := by
      rw [← genericPoint_closure C.C]
      exact closure_minimal (Set.singleton_subset_iff.mpr hgenS) hpreclosed
    exact hqS (hcq ▸ hsub (Set.mem_univ cq))
  have hcpS : j.base cp ∈ S := hcp ▸ hpS
  have hcpng : cp ≠ genericPoint C.C := by
    intro h
    exact hgenAvoid (h ▸ hcpS)
  have hcodim : Order.coheight cp = 1 :=
    coheight_eq_one_of_nongeneric_dim_one C.dimension_one cp hcpng
  exact ⟨C, j, hCx, hij, hgenAvoid, cp, hcodim, hcpS⟩

end Negativity
