import FanoThreefolds.NativeGenusSevenConstructionPentagonOpen
import FanoThreefolds.NativeGenusSevenConstructionPentagonQuotient
import FanoThreefolds.APIGenusEightConstructionUnit15

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio)
universe u
namespace FanoThreefolds.PanelE.GenusSeven.Pentagon
open Spinor
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section

theorem edges_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z : Fin 16 → R) :
    φ ∘ edges z = edges (φ ∘ z) := by
  funext i
  fin_cases i <;> simp [edges]

theorem pentagonVector_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s : R) (t : Fin 5 → R) : φ ∘ pentagonVector s t = pentagonVector (φ s) (φ ∘ t) := by
  funext i
  fin_cases i <;> simp [pentagonVector, vector, matrixEntries]

variable (k : Type u) [Field k]
abbrev testMap := chartPresentation (inclusion k) (0 : Fin 16)
abbrev testValues := coordRatio (inclusion k) (0 : Fin 16)
abbrev testAlgebra := Γ(Slice k, subschemeChart (inclusion k) (0 : Fin 16))

theorem testValues_scalar : testValues k 0 = 1 := by
  change testMap k (dehomCoeff k 0 (X 0)) = 1
  rw [dehomCoeff_X_self, map_one]

theorem testValues_recover : pentagonVector 1 (edges (testValues k)) = testValues k := by
  simpa only [testValues_scalar] using recover_vector (testValues k) (test_relations k 0).2

theorem testValues_residual (i : Fin 5) : residual 1 (edges (testValues k)) i = 0 :=
  (cartan_vector_top 1 _ i).symm.trans ((congrArg
    (fun z => cartanValue z (Fin.castAdd 5 i)) (testValues_recover k)).trans
      (congrFun (test_relations k 0).1 _))

def quotientVector := pentagonVector 1 (coordinate k)
def substitution : MvPolynomial (Fin 15) k →+* AffineAlgebra k :=
  evaluateChart (coefficient k) (0 : Fin 16) (quotientVector k)

private theorem substitution_C (c : k) : substitution k (C c) = coefficient k c :=
  eval₂Hom_C (coefficient k) ((quotientVector k) ∘ (0 : Fin 16).succAbove) c

theorem substitution_coordinates : substitution k ∘ fullChartCoordinates k 0 = quotientVector k :=
  evaluateChart_coordinates _ _ _ rfl

theorem substitution_surjective : Function.Surjective (substitution k) := by
  let lift : MvPolynomial (Fin 5) k →+* MvPolynomial (Fin 15) k :=
    eval₂Hom C (edges (fullChartCoordinates k 0))
  have h : substitution k ∘ edges (fullChartCoordinates k 0) = coordinate k :=
    (edges_map (substitution k) _).trans ((congrArg edges (substitution_coordinates k)).trans
      (edges_vector 1 (coordinate k)))
  have hcomp : (substitution k).comp lift = Ideal.Quotient.mk (affineIdeal k) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      exact (congrArg (substitution k) (eval₂Hom_C C (edges (fullChartCoordinates k 0)) c)).trans
        (substitution_C k c)
    · intro i
      exact (congrArg (substitution k) (eval₂Hom_X' C _ i)).trans (congrFun h i)
  intro c
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨lift f, (DFunLike.congr_fun hcomp f).trans hf⟩

def intoActual : AffineAlgebra k →+* testAlgebra k := by
  let κ := (testMap k).comp C
  let φ := eval₂Hom κ (edges (testValues k))
  have kill : affineIdeal k ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    have h := residual_map φ 1 (X (R := k)) i
    have hv : φ ∘ (MvPolynomial.X (R := k) (σ := Fin 5)) = edges (testValues k) :=
      funext (fun a => eval₂Hom_X' κ _ a)
    rw [map_one, hv] at h
    exact h.trans (testValues_residual k i)
  exact Ideal.Quotient.lift _ φ (fun _ h => RingHom.mem_ker.mp (kill h))

theorem intoActual_vector : (intoActual k) ∘ quotientVector k = testValues k := by
  have h : (intoActual k) ∘ coordinate k = edges (testValues k) := by
    funext a
    exact eval₂Hom_X' ((testMap k).comp C) (edges (testValues k)) a
  calc
    _ = pentagonVector (intoActual k 1) (intoActual k ∘ coordinate k) :=
      pentagonVector_map (intoActual k) 1 (coordinate k)
    _ = _ := by rw [map_one, h, testValues_recover]

theorem intoActual_substitution : (intoActual k).comp (substitution k) = testMap k := by
  apply MvPolynomial.ringHom_ext
  · intro c
    have coeff : intoActual k (coefficient k c) = testMap k (C c) :=
      eval₂Hom_C ((testMap k).comp C) (edges (testValues k)) c
    exact (congrArg (intoActual k) (substitution_C k c)).trans coeff
  · intro i
    let j : Fin 16 := 0
    have evalVar : substitution k (MvPolynomial.X i) = quotientVector k (j.succAbove i) :=
      eval₂Hom_X' (coefficient k) ((quotientVector k) ∘ j.succAbove) i
    have recover : intoActual k (quotientVector k (j.succAbove i)) =
        testMap k (dehomCoeff k j (MvPolynomial.X (j.succAbove i))) :=
      congrFun (intoActual_vector k) (j.succAbove i)
    exact (congrArg (intoActual k) evalVar).trans
      (recover.trans (congrArg (testMap k) (dehomCoeff_X_succAbove k j i)))

theorem kernels_equal : RingHom.ker (testMap k) = RingHom.ker (substitution k) := by
  apply le_antisymm
  · rw [show RingHom.ker (testMap k) = _ from formsChartKernel familyDegree (family k) 0]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply RingHom.mem_ker.mpr
    let φ := (substitution k).comp (dehomCoeff k 0)
    change φ (family k i).val = 0
    have vars : φ ∘ (MvPolynomial.X (R := k) (σ := Fin 16)) = quotientVector k :=
      substitution_coordinates k
    cases i with
    | inl a =>
      exact (evalCartanHom φ a).trans ((congrArg (fun z => cartanValue z a) vars).trans
        (congrFun (vector_valid (coordinate k) (coordinate_rel k)) a))
    | inr a =>
      exact (eval_rows φ a).trans ((congrArg (fun z => rowValue z a) vars).trans
        (congrFun (rows_vector 1 (coordinate k)) a))
  · intro p hp
    rw [← intoActual_substitution k]
    apply RingHom.mem_ker.mpr
    change intoActual k (substitution k p) = 0
    rw [RingHom.mem_ker.mp hp, map_zero]

def actualChart : testAlgebra k ≃+* AffineAlgebra k :=
  FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation _ _
    (chartPresentation_surjective (inclusion k) 0) (substitution_surjective k) (kernels_equal k)

theorem actualChart_scalar (a : k) : actualChart k (testMap k (C a)) = coefficient k a := by
  have e := FanoThreefolds.PanelE.API20261208.GenusEight.Frame.samePresentation_apply _ _
    (chartPresentation_surjective (inclusion k) 0) (substitution_surjective k) (kernels_equal k) (C a)
  exact e.trans (substitution_C k a)

end
end FanoThreefolds.PanelE.GenusSeven.Pentagon
