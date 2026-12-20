import FanoThreefolds.NativeGenusTenConstructionCutPresentation
import FanoThreefolds.NativeGenusSevenExistenceQuotientKernel
import FanoThreefolds.APIGenusEightConstructionUnit19

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.API20261208.GenusEight
open FanoThreefolds.PanelE.GenusSeven.Existence (quotientKernel_of_rows)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)

universe u
namespace FanoThreefolds.PanelE.GenusTen.Adjoint
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k] {n : ℕ}

abbrev relativeRing (L : Fin n → Lin k) (i : Fin 6) := Jets.Ring (evaluateRow i ∘ L)

def quotientMap (L : Fin n → Lin k) (i : Fin 6) :
    MvPolynomial (Fin 13) k →+* relativeRing L i :=
  (Ideal.Quotient.mk _).comp (graphAlgebra i).toRingHom

variable (L : Fin n → Lin k) {Y : Scheme.{u}} (j : Y ⟶ Plane k) [IsClosedImmersion j]
    (ker : j.ker = cut L)

include ker in
theorem quotientMap_kernel (i : Fin 6) :
    RingHom.ker (quotientMap L i) = RingHom.ker (chartPresentation j (pivotIndex i)) := by
  rw [cut_kernel L j ker i]
  exact quotientKernel_of_rows (graphAlgebra i).toRingHom
    (graphAlgebra_surjective i) (dehomLin (pivotIndex i) ∘ L)

/-- The affine chart of the given closed immersion has exactly the five graph
variables modulo the restrictions of the specified linear forms. -/
def cutChart (i : Fin 6) : relativeRing L i ≃+* Γ(Y, subschemeChart j (pivotIndex i)) :=
  Frame.samePresentation (quotientMap L i) (chartPresentation j (pivotIndex i))
    (Ideal.Quotient.mk_surjective.comp (graphAlgebra_surjective i))
    (chartPresentation_surjective _ _) (quotientMap_kernel L j ker i)

theorem cutChart_apply (i : Fin 6) (a : MvPolynomial (Fin 13) k) :
    cutChart L j ker i (quotientMap L i a) = chartPresentation j (pivotIndex i) a :=
  Frame.samePresentation_apply _ _ _ _ _ _

theorem cutChart_coordinate (i : Fin 6) (a : Fin 14) :
    cutChart L j ker i (quotientMap L i (dehomCoeff k (pivotIndex i) (X a))) =
      coordRatio j (pivotIndex i) a :=
  cutChart_apply L j ker i _

theorem cutChart_over (i : Fin 6) :
    ((j ≫ projToSpecCoeff k 13).appLE ⊤ (subschemeChart j (pivotIndex i)) le_top).hom.comp
      (Jets.coeffEquiv k).toRingHom =
        (cutChart L j ker i).toRingHom.comp (algebraMap k (relativeRing L i)) := by
  apply RingHom.ext
  intro a
  have h : quotientMap L i (C a) = algebraMap k (relativeRing L i) a :=
    congrArg (Ideal.Quotient.mk _) ((graphAlgebra i).commutes a)
  exact (chartPresentation_C j (pivotIndex i) a).symm.trans
    ((cutChart_apply L j ker i (C a)).symm.trans (congrArg (cutChart L j ker i) h))

/-- Specialization to the literal two-row ideal and the original structure map. -/
theorem suppliedChart_over (H : Fin 2 → Lin k) (h : j.ker = sectionIdeal H)
    (s : Y ⟶ Spec (.of k)) (hbase : j ≫ projToSpecCoeff k 13 = s) (i : Fin 6) :
    (s.appLE ⊤ (subschemeChart j (pivotIndex i)) le_top).hom.comp (Jets.coeffEquiv k).toRingHom =
      (cutChart H j h i).toRingHom.comp (algebraMap k (relativeRing H i)) := by
  subst s
  exact cutChart_over H j h i

/-- The supplied hypotheses force a nonzero two-by-two Jacobian minor at
every common zero on each chart. No regular-sequence assumption is used. -/
theorem suppliedChart_full (H : Fin 2 → Lin k) (h : j.ker = sectionIdeal H)
    (s : Y ⟶ Spec (.of k)) (hbase : j ≫ projToSpecCoeff k 13 = s) (sm : Smooth s)
    (dim : topologicalKrullDim Y = 3) (i : Fin 6) : Jets.Full (evaluateRow i ∘ H) := by
  letI := sm
  have count : Nat.card Vars.{u} = 3 + 2 := (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 5)
  exact Jets.full_of_affine_expected s _ _ (cutChart H j h i)
    (suppliedChart_over j H h s hbase i) (isAffineOpen_subschemeChart j (pivotIndex i)) count dim.le

end
end FanoThreefolds.PanelE.GenusTen.Adjoint
