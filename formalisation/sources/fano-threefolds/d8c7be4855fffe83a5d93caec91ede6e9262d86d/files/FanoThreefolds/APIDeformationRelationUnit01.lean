import FanoThreefolds.APIDeformationRelationTarget

open AlgebraicGeometry CategoryTheory

universe u
namespace FanoThreefolds.PanelF.API20261208

variable {k : Type u} [Field k]

theorem overIso_refl (X : SchemeOverField k) : OverIso X X :=
  ⟨Iso.refl X.obj, Category.id_comp X.map⟩

theorem overIso_symm {X Z : SchemeOverField k} (h : OverIso X Z) : OverIso Z X := by
  obtain ⟨e, triangle⟩ := h
  exact ⟨e.symm, e.inv_comp_eq.mpr triangle.symm⟩

theorem familyLink_symm {X Z : SchemeOverField k} (h : FamilyLink X Z) : FamilyLink Z X := by
  obtain ⟨B, b, D, p, q, conn, ft, qc, sep, hp, hq, e, i⟩ := h
  exact ⟨B, b, D, q, p, conn, ft, qc, sep, hq, hp, i, e⟩

theorem deformation_equivalence : Equivalence (DeformationEquivalent (k := k)) := by
  refine ⟨fun _ => Relation.ReflTransGen.refl, ?_, ?_⟩
  · intro X Z chain
    induction chain with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ step ih =>
      exact Relation.ReflTransGen.head
        (step.elim (fun e => Or.inl (overIso_symm e)) (fun h => Or.inr (familyLink_symm h))) ih
  · intro X Y Z hXY hYZ
    exact Relation.ReflTransGen.trans hXY hYZ

theorem deformation_iso_compatibility : IsomorphismCompatibility k := by
  intro X X' Z Z' e i
  have hX : DeformationEquivalent X X' := Relation.ReflTransGen.single (Or.inl e)
  have hZ : DeformationEquivalent Z Z' := Relation.ReflTransGen.single (Or.inl i)
  have eqv := deformation_equivalence (k := k)
  exact ⟨fun h => eqv.trans (eqv.symm hX) (eqv.trans h hZ),
    fun h => eqv.trans hX (eqv.trans h (eqv.symm hZ))⟩

theorem deformation_family_membership : FamilyMembership k :=
  fun _ _ link => Relation.ReflTransGen.single (Or.inr link)

theorem deformation_parameter_comparison : ParameterComparison k := by
  intro B b D conn ft qc sep p q hp hq
  exact deformation_family_membership _ _
    ⟨B, b, D, p, q, conn, ft, qc, sep, hp, hq, overIso_refl _, overIso_refl _⟩

theorem deformation_universal_property : UniversalProperty k := by
  intro r eqv iso link X Z chain
  induction chain with
  | refl => exact eqv.refl X
  | tail _ step ih => exact eqv.trans ih (step.elim (iso _ _) (link _ _))

end FanoThreefolds.PanelF.API20261208
