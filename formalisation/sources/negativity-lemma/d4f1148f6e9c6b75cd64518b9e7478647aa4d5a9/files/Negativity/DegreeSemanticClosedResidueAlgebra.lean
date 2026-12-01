import Negativity.DegreeSemanticClosedResidueFinite

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

private theorem fieldSpec_fromSpecResidueField_eq_iso
    {k : Type u} [Field k] (y : Spec (.of k)) :
    Spec.map (Scheme.Spec.residueFieldIsoOfField y).inv =
      (Spec (.of k)).fromSpecResidueField y := by
  simp [Scheme.Spec.residueFieldIsoOfField,
    Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq,
    Scheme.Γevaluation, Scheme.evaluation, ← Spec.map_comp]

theorem proper_curve_residue_preimage_eq
    {k : Type u} [Field k]
    {C : Scheme.{u}} (sC : C ⟶ Spec (.of k)) (x : C) :
    Spec.preimage (C.fromSpecResidueField x ≫ sC) =
      (Scheme.Spec.residueFieldIsoOfField (sC x)).inv ≫
        sC.residueFieldMap x := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp,
    fieldSpec_fromSpecResidueField_eq_iso]
  exact (sC.SpecMap_residueFieldMap_fromSpecResidueField x).symm

theorem proper_curve_residueDegree_pos_of_ne_genericPoint
    {k : Type u} [Field k]
    {C : Scheme.{u}} [IsIntegral C]
    (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (x : C) (hx : x ≠ genericPoint C) :
    0 < sC.residueDegree x := by
  let g := C.fromSpecResidueField x ≫ sC
  haveI : IsFinite g := proper_curve_closed_point_to_base_isFinite sC hC x hx
  have hfin : (Spec.preimage g).hom.Finite := by
    rw [← IsFinite.SpecMap_iff, Spec.map_preimage]
    exact inferInstance
  have hresfin : (sC.residueFieldMap x).hom.Finite := by
    rw [proper_curve_residue_preimage_eq sC x] at hfin
    change ((sC.residueFieldMap x).hom.comp
      (Scheme.Spec.residueFieldIsoOfField (sC x)).inv.hom).Finite at hfin
    exact RingHom.Finite.of_comp_finite hfin
  unfold Scheme.Hom.residueDegree
  letI := (sC.residueFieldMap x).hom.toAlgebra
  haveI : Module.Finite ((Spec (.of k)).residueField (sC x))
      (C.residueField x) := hresfin
  exact Module.finrank_pos

end Negativity
