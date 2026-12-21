import FanoThreefolds.PanelBRemainingProposals
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceZero
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section

variable {k : Type u} [Field k]

private theorem coefficientArrow_base {K : Type u} [Field K] [Algebra k K] :
    coefficientScalarMap k K ≫ coefficientStructure k =
      coefficientStructure K ≫ scalarStructure k K := by
  have hz : (coefficientScalarHom k K).gradedZeroRingHom.comp
        (algebraMap k (coefficientGrading k 0)) =
      (algebraMap K (coefficientGrading K 0)).comp (algebraMap k K) := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    exact MvPolynomial.map_C (algebraMap k K) a
  simp only [coefficientStructure,coefficientScalarMap,scalarStructure,Proj.map_toSpecZero_assoc,
    ← Spec.map_comp,← CommRingCat.ofHom_comp,Category.assoc,hz]

private theorem coefficientPoint_base (c : CoefficientIndex → k) (a : CoefficientIndex)
    (ha : c a ≠ 0) :
    Points.coefficientPoint k c a ha ≫ coefficientStructure k = 𝟙 _ := by
  have h : (Points.coefficientLineHom k c).gradedZeroRingHom.comp
      (algebraMap k (coefficientGrading k 0)) = algebraMap k (polyGrading k 0 0) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact MvPolynomial.eval₂Hom_C _ _ _
  have tri : Proj.map (Points.coefficientLineHom k c)
      (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c a ha)) ≫
        coefficientStructure k = projToSpecCoeff k 0 := by
    simp only [coefficientStructure,projToSpecCoeff,Proj.map_toSpecZero_assoc,
      ← Spec.map_comp,← CommRingCat.ofHom_comp,Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap,h]
  simpa only [Points.coefficientPoint,Category.assoc,tri] using Points.zeroSpacePoint_is_over_field k

@[reassoc] theorem parameterPoint_base {K : Type u} [Field K] [Algebra k K]
    (F : polyGrading K 4 3) (a : CoefficientIndex) (ha : coefficientTuple K F a ≠ 0) :
    parameterPoint k K F a ha ≫ coefficientStructure k = scalarStructure k K := by
  rw [parameterPoint,Category.assoc,coefficientArrow_base,← Category.assoc,
    coefficientPoint_base,Category.id_comp]

private def lineScale (a : kˣ) : polyGrading k 0 →+*ᵍ polyGrading k 0 where
  __ := MvPolynomial.eval₂Hom MvPolynomial.C (fun i => C (a : k) * X i)
  map_mem hp := (MvPolynomial.mem_homogeneousSubmodule _ _).2 (by
    have h := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hp).aeval
      (fun i => C (a : k) * X i) (fun i => (MvPolynomial.isHomogeneous_X k i).C_mul (a : k))
    simpa using h)

private theorem lineScale_surj (a : kˣ) : Function.Surjective (lineScale a) := by
  intro f
  refine ⟨lineScale a⁻¹ f,?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simp [lineScale]
  | add p q x y => rw [map_add,map_add,x,y]
  | mul_X p i h =>
    rw [map_mul, map_mul, h]
    congr 1
    change (lineScale a) (MvPolynomial.eval₂Hom C (fun j => C (↑a⁻¹ : k) * X j) (X i)) = X i
    rw [eval₂Hom_X', map_mul]
    change MvPolynomial.eval₂Hom C _ (C (↑a⁻¹ : k)) * MvPolynomial.eval₂Hom C _ (X i) = X i
    rw [eval₂Hom_C, eval₂Hom_X', ← mul_assoc, ← C_mul]
    simp

private theorem lineScale_map_id (c : kˣ) :
    Proj.map (lineScale c) (Proj.irrelevant_le_map_of_surjective _ (lineScale_surj c)) = 𝟙 _ := by
  let e := (polynomialComparison k 0).iso
  have proj_eq : projToSpecCoeff k 0 = e.inv ≫
      (projectiveSpaceOver 0 (Spec (.of k)) ↘ Spec (.of k)) :=
    (Iso.eq_inv_comp e).2 (polynomialComparison k 0).toBase
  letI : IsIso (projToSpecCoeff k 0) := by rw [proj_eq]; infer_instance
  apply (cancel_mono (projToSpecCoeff k 0)).1
  have h : (lineScale c).gradedZeroRingHom.comp (algebraMap k (polyGrading k 0 0)) =
      algebraMap k (polyGrading k 0 0) := by
    apply RingHom.ext
    intro r
    apply Subtype.ext
    exact MvPolynomial.eval₂Hom_C _ _ _
  simp only [Category.id_comp,projToSpecCoeff,Proj.map_toSpecZero_assoc,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,Stacks.ProjBaseChange.projZeroRingHom'_comp_algebraMap,h]

/-- Both the chosen nonzero coordinate and the common unit factor disappear on the
actual scheme-valued coefficient point. -/
theorem coefficientPoint_rescale (a : kˣ) (c c' : CoefficientIndex → k)
    (equal : ∀ i, c' i = (a : k) * c i) (i j : CoefficientIndex)
    (hi : c i ≠ 0) (hj : c' j ≠ 0) :
    Points.coefficientPoint k c' j hj = Points.coefficientPoint k c i hi := by
  have hom : Points.coefficientLineHom k c' = (lineScale a).comp (Points.coefficientLineHom k c) := by
    apply GradedRingHom.toRingHom_injective
    apply MvPolynomial.ringHom_ext
    · intro r
      change Points.coefficientLineHom k c' (C r) = lineScale a (Points.coefficientLineHom k c (C r))
      simp [Points.coefficientLineHom, lineScale]
    · intro v
      change Points.coefficientLineHom k c' (X v) = lineScale a (Points.coefficientLineHom k c (X v))
      simp only [Points.coefficientLineHom, lineScale, GradedRingHom.coe_mk, eval₂Hom_X',
        map_mul, eval₂Hom_C, equal]
      ac_rfl
  have hcomp : Proj.map (Points.coefficientLineHom k c')
      (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c' j hj)) =
      Proj.map (Points.coefficientLineHom k c)
        (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c i hi)) := by
    simpa only [hom, lineScale_map_id, Category.id_comp] using
      (Proj.map_comp (Points.coefficientLineHom k c) (lineScale a)
        (Proj.irrelevant_le_map_of_surjective _ (Points.coefficientLineHom_surjective k c i hi))
        (Proj.irrelevant_le_map_of_surjective _ (lineScale_surj a)))
  exact congrArg (fun t => Points.zeroSpacePoint k ≫ t) hcomp

theorem parameterPoint_rescale {K : Type u} [Field K] [Algebra k K]
    (P Q : polyGrading K 4 3) (a : Kˣ) (same : P.val = (a : K) • Q.val)
    (i j : CoefficientIndex) (hi : coefficientTuple K P i ≠ 0) (hj : coefficientTuple K Q j ≠ 0) :
    parameterPoint k K P i hi = parameterPoint k K Q j hj := by
  apply congrArg (· ≫ coefficientScalarMap k K)
  refine coefficientPoint_rescale a (coefficientTuple K Q) (coefficientTuple K P) ?_ j i hj hi
  intro v
  simp [coefficientTuple,same,MvPolynomial.coeff_smul,smul_eq_mul]

end
end FanoThreefolds.PanelB.CubicFamily
