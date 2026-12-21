import FanoThreefolds.NativeGenusNineConstructionCoordinates
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.SectionsToProjectiveSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.ProjectiveSpaceChartRatio

universe u
namespace FanoThreefolds.PanelE.GenusNine

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

def signedValue {R : Type*} [Neg R] (q : Fin 14 → R) (p : Bool × Fin 14) : R :=
  if p.1 then -q p.2 else q p.2

theorem signedValue_flip {R : Type*} [AddGroup R] (q : Fin 14 → R) (p : Bool × Fin 14) :
    signedValue q (flipSlot p) = -signedValue q p := by
  rcases p with ⟨b, i⟩
  cases b <;> simp [signedValue, flipSlot]

noncomputable def orderedValues {R : Type*} [Neg R] (q : Fin 14 → R)
    (t : Fin (orderedDimension + 1)) : R :=
  let c := (Grassmannian.pluckerIndexEquiv 3 6).symm t
  signedValue q (orderedSlot (c 0) (c 1) (c 2))

theorem orderedValues_positive {R : Type*} [Neg R] (q : Fin 14 → R) (i : Fin 14) :
    orderedValues q (positiveIndex i) = q i := by
  simp [orderedValues, positiveIndex, positive_slot, signedValue]

theorem span_orderedValues {R : Type*} [CommRing R] (q : Fin 14 → R) :
    Ideal.span (Set.range (orderedValues q)) = Ideal.span (Set.range q) := by
  apply le_antisymm <;> apply Ideal.span_le.mpr
  · rintro _ ⟨t, rfl⟩
    let c := (Grassmannian.pluckerIndexEquiv 3 6).symm t
    let s := orderedSlot (c 0) (c 1) (c 2)
    change (if s.1 then -q s.2 else q s.2) ∈ Ideal.span (Set.range q)
    have hi : q s.2 ∈ Ideal.span (Set.range q) := Ideal.subset_span ⟨s.2, rfl⟩
    split
    · exact (Ideal.span (Set.range q)).neg_mem hi
    · exact hi
  · rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨positiveIndex i, orderedValues_positive q i⟩

/-- The closed linear embedding of the primitive projective space takes a
unimodular family of fourteen sections to its signed ordered coordinates. -/
theorem primitiveSections_triangle {T : Scheme.{u}} (q : Fin 14 → Γ(T, ⊤))
    (hq : Ideal.span (Set.range q) = ⊤) :
    toProjectiveSpaceAtUniverse q hq ≫ primitiveEmbedding (ULift.{u} ℤ) =
      toProjectiveSpaceAtUniverse (orderedValues q) ((span_orderedValues q).trans hq) := by
  let φ := primitiveProjection (ULift.{u} ℤ)
  have ev : (sectionsHom q).comp φ.toRingHom = sectionsHom (orderedValues q) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change sectionsHom q (aeval (orderedVariable _) (C a)) = sectionsHom (orderedValues q) (C a)
      simp [sectionsHom]
    · intro t
      change sectionsHom q (aeval (orderedVariable _) (X t)) = sectionsHom (orderedValues q) (X t)
      simp only [aeval_X, sectionsHom_X]
      let c := (Grassmannian.pluckerIndexEquiv 3 6).symm t
      let p := orderedSlot (c 0) (c 1) (c 2)
      change sectionsHom q (if p.1 then -X p.2 else X p.2) = if p.1 then -q p.2 else q p.2
      split <;> simp
  have hi : (HomogeneousIdeal.irrelevant (coordGrading.{u} orderedDimension)).toIdeal.map
      ((sectionsHom q).comp φ.toRingHom) = ⊤ := by
    rw [ev]
    exact map_irrelevant_eq_top _ ((span_orderedValues q).trans hq)
  exact (Proj.fromOfGlobalSections_comp_map φ
    (Proj.irrelevant_le_map_of_surjective _ (primitiveProjection_surjective _))
    (sectionsHom q) (map_irrelevant_eq_top q hq) hi).trans
    (by simp only [toProjectiveSpaceAtUniverse, ev])

/-- The same triangle for the polynomial model over the original coefficient
field, with the actual coefficient map on a family of scheme points. -/
theorem polynomialSections_ordered {k : Type u} [Field k] {T : Scheme.{u}}
    (κ : k →+* Γ(T, ⊤)) (q : Fin 14 → Γ(T, ⊤)) (hq : Ideal.span (Set.range q) = ⊤) :
    Proj.fromOfGlobalSections (polyGrading k 13) (eval₂Hom κ q)
        (map_irrelevant_eval₂Hom_eq_top κ q hq) ≫ toOrderedPlucker k =
      toProjectiveSpaceAtUniverse (orderedValues q) ((span_orderedValues q).trans hq) := by
  simp only [toOrderedPlucker, ← polynomialComparison_iso_hom_comp_coordinateProjMap k 13,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, fromOfGlobalSections_comp_coordinateProjMap]
  exact primitiveSections_triangle q hq

end FanoThreefolds.PanelE.GenusNine
