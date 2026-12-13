import FanoThreefolds.NativeGenusSixConstructionOrdinaryExtension
import FanoThreefolds.NativeGenusSixConstructionOrdinaryPolynomial
import FanoThreefolds.PanelBGrassmannianPicardAdjunction

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB FanoThreefolds.PanelB.LinearSection
open FanoThreefolds.PanelG.RegularCut (cutTwist)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

private theorem pair_ideal (c : Fin 3 × Fin 10 → k) :
    (⨆ i, formIdeal k 1 (pencilRows c i)) =
      formIdeal k 1 (coefficientLinearForms k c 0) ⊔ formIdeal k 1 (coefficientLinearForms k c 1) := by
  let a := fun i => formIdeal k 1 (pencilRows c i)
  refine le_antisymm (iSup_le fun i => ?_) (sup_le (le_iSup a 0) (le_iSup a 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

theorem prefix_two_ideal (c : Fin 3 × Fin 10 → k) :
    prefixIdeal c 2 = pluckerIdeal k ⊔ (⨆ i, formIdeal k 1 (pencilRows c i)) := by
  have h0 : prefixIdeal c 0 = pluckerIdeal k := prefixNet_zero_ideal c
  have h1 : prefixIdeal c 1 = prefixIdeal c 0 ⊔ formIdeal k 1 (coefficientLinearForms k c 0) :=
    prefixIdeal_succ c 0
  have h2 : prefixIdeal c 2 = prefixIdeal c 1 ⊔ formIdeal k 1 (coefficientLinearForms k c 1) :=
    prefixIdeal_succ c 1
  rw [h2, h1, h0, pair_ideal, sup_assoc]

theorem pencilQuadricIdeal_eq (c : Fin 3 × Fin 10 → k) (Q : polyGrading k 9 2) :
    pencilQuadricIdeal c Q = prefixIdeal c 2 ⊔ formIdeal k 2 Q := by
  rw [pencilQuadricIdeal, mixedIdeal, iSup_fin_three, prefix_two_ideal, pair_ideal,
    ← sup_assoc (pluckerIdeal k)] <;> rfl

/-- Any smooth mixed section of expected dimension can be written as a
quadric section of the second prefix of a smooth net of three hyperplanes. -/
theorem mixed_section_as_prefix [IsAlgClosed k] {X : Scheme.{u}}
    (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) [IsClosedImmersion v]
    (K : Fin 2 → One k 9) (Q : polyGrading k 9 2) (ind : LinearIndependent k K)
    (image : v.ker = (pluckerIdeal k ⊔ (⨆ i, formIdeal k 1 (K i))) ⊔ formIdeal k 2 Q)
    (smooth : Smooth (v ≫ projToSpecCoeff k 9)) (dim : topologicalKrullDim X = 3) :
    ∃ c : Fin 3 × Fin 10 → k, IsSmoothExpectedSection k c ∧
      v.ker = prefixIdeal c 2 ⊔ formIdeal k 2 Q := by
  obtain ⟨c,hc⟩ := coefficientLinearForms_surjective k ![K 0,K 1,0]
  have rows : pencilRows c = K := by
    funext i
    unfold pencilRows
    rw [hc]
    fin_cases i <;> rfl
  let D := pencilQuadricIdeal c Q
  have eq : D.subschemeι.ker = v.ker := by
    rw [D.ker_subschemeι, image]
    change pencilQuadricIdeal c Q = _
    rw [pencilQuadricIdeal_eq, prefix_two_ideal, rows]
  let f := IsClosedImmersion.lift D.subschemeι v eq.le
  letI : IsIso f := IsClosedImmersion.isIso_lift D.subschemeι v eq
  let e := asIso f
  have triangle : e.hom ≫ D.subschemeι = v := IsClosedImmersion.lift_fac _ _ _
  have back : e.inv ≫ (v ≫ projToSpecCoeff k 9) = D.subschemeι ≫ projToSpecCoeff k 9 := by
    rw [← triangle, Category.assoc, e.inv_hom_id_assoc]
  letI := smooth
  letI : Smooth (D.subschemeι ≫ projToSpecCoeff k 9) :=
    (congrArg Smooth back).mp (inferInstance : Smooth (e.inv ≫ (v ≫ projToSpecCoeff k 9)))
  have dimD : topologicalKrullDim D.subscheme = 3 :=
    (IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso e).isHomeomorph).symm.trans dim
  obtain ⟨d,hd,good⟩ := extend_pencil_to_smooth_net c Q (rows.symm ▸ ind) dimD.le
  exact ⟨d,good,by rw [image, prefix_two_ideal, hd, rows]⟩

/-- The original ordinary threefold is a polarized quadric section of a
smooth degree-five fourfold over its given field. -/
theorem ordinary_prefix_presentation [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (outside : Vertex.point k ∉ (linearIdeal L).support)
    (overField : j ≫ projToSpecCoeff k 10 = s) (image : j.ker = sectionIdeal L Q)
    (dim : topologicalKrullDim X = 3) :
    ∃ (v : X ⟶ AlgebraicGeometry.Proj (polyGrading k 9)) (c : Fin 3 × Fin 10 → k)
      (F : polyGrading k 9 2), IsClosedImmersion v ∧ IsSmoothExpectedSection k c ∧
      v ≫ projToSpecCoeff k 9 = s ∧ v.ker = prefixIdeal c 2 ⊔ formIdeal k 2 F ∧
      Nonempty (cutTwist j 1 ≅ cutTwist v 1) := by
  obtain ⟨v,K,F,closed,lin,base,ker,pol⟩ :=
    exists_ordinary_polynomial_presentation s j L Q ind outside overField image
  letI := closed
  obtain ⟨c,good,eq⟩ := mixed_section_as_prefix v K F lin ker
    ((congrArg Smooth base).mpr (inferInstance : Smooth s)) dim
  exact ⟨v,c,F,closed,good,base,eq,pol⟩

end FanoThreefolds.PanelE.GenusSix.Ordinary
