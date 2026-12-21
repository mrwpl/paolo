import DelPezzo.CastelnuovoLowDegreeIncidence
import StacksFrontier.RingTheory.GradedAlgebra.WeightedPresentation
import StacksFrontier.AlgebraicGeometry.HomogeneousQuotient.Basic
import StacksFrontier.AlgebraicGeometry.ProjClosedImmersion.Basic
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.CoefficientBaseChangeCartesian

open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.ProjectiveCohomology Stacks.RingTheory.HomogeneousQuotient

universe u

namespace DelPezzo.LowDegreeIncidence

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

variable {k : Type u} [Field k]

/-- A homogeneous relation in four explicitly weighted projective coordinates. -/
structure HypersurfaceEquation (k : Type u) [Field k] where
  weights : Fin 4 → ℕ
  degree : ℕ
  polynomial : MvPolynomial (Fin 4) k
  homogeneous : IsWeightedHomogeneous weights polynomial degree

namespace HypersurfaceEquation

variable (H : HypersurfaceEquation k)

def ideal : HomogeneousIdeal (weightedHomogeneousSubmodule k H.weights) :=
  ⟨Ideal.span {H.polynomial}, Ideal.homogeneous_span _ _ (by
    rintro a ha
    obtain rfl : a = H.polynomial := Set.mem_singleton_iff.mp ha
    exact ⟨H.degree, H.homogeneous⟩)⟩

abbrev grading := quotientGrading (weightedHomogeneousSubmodule k H.weights) H.ideal

def model : Scheme.{u} := AlgebraicGeometry.Proj H.grading

def toField : H.model ⟶ Spec (.of k) :=
  Proj.toSpecZero H.grading ≫ Spec.map (CommRingCat.ofHom (algebraMap k (H.grading 0)))

/-- Fixing the two binary coordinates and solving the homogeneous equation produces a closed
projective line on the hypersurface, compatibly with the structure map over k. -/
theorem exists_projectiveLine_of_binary_substitution (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : ∀ i, (v i).IsHomogeneous (H.weights i))
    (h₀ : v 0 = X 0) (h₁ : v 1 = X 1) (hF : aeval v H.polynomial = 0) :
    ∃ j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ H.model,
      IsClosedImmersion j ∧ j ≫ H.toField = projModelToSpec k 1 := by
  let g := MvPolynomial.aeval (R := k) v
  let a := Ideal.Quotient.liftₐ H.ideal.toIdeal g
    (show H.ideal.toIdeal ≤ RingHom.ker g.toRingHom from
      (Ideal.span_singleton_le_iff_mem _).mpr hF)
  let φ : H.grading →+*ᵍ polyGrading k 1 :=
    { __ := a.toRingHom
      map_mem := by
        intro n b hb
        obtain ⟨c, hc, rfl⟩ := (mem_quotientGrading_iff _ _).mp hb
        exact GradedAlgebra.aeval_mem_grading_of_isWeightedHomogeneous (polyGrading k 1) h hc }
  let inc := MvPolynomial.aeval (R := k) (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 4) k)
  have hi : g.comp inc = AlgHom.id k (MvPolynomial (Fin 2) k) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [g, inc, h₀, h₁]
  have hs : Function.Surjective φ := fun b =>
    ⟨Ideal.Quotient.mk _ (inc b), AlgHom.congr_fun hi b⟩
  let j := Proj.map φ (Proj.irrelevant_le_map_of_surjective φ hs)
  refine ⟨j, Proj.isClosedImmersion_map_of_surjective (Proj.irrelevant_le_map_of_surjective φ hs) hs, ?_⟩
  have hh : φ.gradedZeroRingHom.comp (algebraMap k (H.grading 0)) = algebraMap k ((polyGrading k 1) 0) := by
    ext1 r
    exact Subtype.ext (a.commutes r)
  change Proj.map _ _ ≫ Proj.toSpecZero _ ≫ Spec.map _ = _
  rw [Proj.map_toSpecZero_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hh,
    toSpecZero_comp_Spec_map_ofHom_algebraMap]

end HypersurfaceEquation

namespace Cubic

private def weights : Fin 4 → ℕ := (1 : Fin 4 → ℕ)

/-- The cubic surface with the specified coefficients. -/
def equation (x : Fin 20 → k) : HypersurfaceEquation k where
  weights := weights
  degree := 3
  polynomial := form (fun i => MvPolynomial.C (x i)) (X 0) (X 1) (X 2) (X 3)
  homogeneous := by
    have h0 : IsWeightedHomogeneous weights (X 0 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 0
    have h1 : IsWeightedHomogeneous weights (X 1 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 1
    have h2 : IsWeightedHomogeneous weights (X 2 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 2
    have h3 : IsWeightedHomogeneous weights (X 3 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 3
    have c (r : k) := isWeightedHomogeneous_C weights r
    have hn1 := ((h0.pow 2).mul h2).add ((h1.pow 2).mul h3)
    have hn2 := (hn1).add (((c (x 0)).mul (h0.pow 2)).mul (h2))
    have hn3 := (hn2).add ((((c (x 1)).mul (h0)).mul (h1)).mul (h2))
    have hn4 := (hn3).add (((c (x 2)).mul (h1.pow 2)).mul (h2))
    have hn5 := (hn4).add (((c (x 3)).mul (h0.pow 2)).mul (h3))
    have hn6 := (hn5).add ((((c (x 4)).mul (h0)).mul (h1)).mul (h3))
    have hn7 := (hn6).add (((c (x 5)).mul (h1.pow 2)).mul (h3))
    have hn8 := (hn7).add (((c (x 6)).mul (h0)).mul (h2.pow 2))
    have hn9 := (hn8).add (((c (x 7)).mul (h1)).mul (h2.pow 2))
    have hn10 := (hn9).add ((((c (x 8)).mul (h0)).mul (h2)).mul (h3))
    have hn11 := (hn10).add ((((c (x 9)).mul (h1)).mul (h2)).mul (h3))
    have hn12 := (hn11).add (((c (x 10)).mul (h0)).mul (h3.pow 2))
    have hn13 := (hn12).add (((c (x 11)).mul (h1)).mul (h3.pow 2))
    have hn14 := (hn13).add ((c (x 12)).mul (h2.pow 3))
    have hn15 := (hn14).add (((c (x 13)).mul (h2.pow 2)).mul (h3))
    have hn16 := (hn15).add (((c (x 14)).mul (h2)).mul (h3.pow 2))
    have hn17 := (hn16).add ((c (x 15)).mul (h3.pow 3))
    have hb0 := (hn17).add ((c (x 16)).mul (h0.pow 3))
    have hb1 := (hb0).add (((c (x 17)).mul (h0.pow 2)).mul (h1))
    have hb2 := (hb1).add (((c (x 18)).mul (h0)).mul (h1.pow 2))
    have hb3 := (hb2).add ((c (x 19)).mul (h1.pow 3))
    exact hb3

set_option maxHeartbeats 1600000 in
/-- On every marked field-valued member, the displayed line determines an actual
closed projective line on its surface. -/
theorem exists_embedded_line (x : Fin 20 → k) :
    ∃ j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ (equation (coefficients x)).model,
      IsClosedImmersion j ∧ j ≫ (equation (coefficients x)).toField = projModelToSpec k 1 := by
  let a (i : Fin 20) : MvPolynomial (Fin 2) k := MvPolynomial.C (x i)
  let z := lineZ a (X 0) (X 1)
  let w := lineW a (X 0) (X 1)
  let v : Fin 4 → MvPolynomial (Fin 2) k := ![X 0, X 1, z, w]
  have hlin (b c : k) : ((MvPolynomial.C b * X 0 + MvPolynomial.C c * X 1 : MvPolynomial (Fin 2) k)).IsHomogeneous 1 :=
    ((isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X k 0)).add ((isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X k 1))
  refine (equation (coefficients x)).exists_projectiveLine_of_binary_substitution v ?_ rfl rfl ?_
  · intro i
    fin_cases i
    · exact isHomogeneous_X k 0
    · exact isHomogeneous_X k 1
    · exact hlin (x 16) (x 17)
    · exact hlin (x 18) (x 19)
  · have hc (i : Fin 20) : MvPolynomial.C (coefficients x i) = coefficients a i := by
      fin_cases i <;> simp [coefficients, a, map_ofNat]
    have hf := restrict_to_line a (X 0) (X 1)
    change MvPolynomial.aeval v (form (fun i => MvPolynomial.C (coefficients x i)) (X 0) (X 1) (X 2) (X 3)) = 0
    simp only [form, normalTerms, map_add, map_mul, map_pow, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hc, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] at *
    exact hf

end Cubic

namespace Quartic

private def weights : Fin 4 → ℕ := ![1, 1, 1, 2]

/-- The double plane covering the quartic with the specified coefficients. -/
def equation (x : Fin 15 → k) : HypersurfaceEquation k where
  weights := weights
  degree := 4
  polynomial := X 3 ^ 2 - (form (fun i => MvPolynomial.C (x i)) (X 0) (X 1) (X 2))
  homogeneous := by
    have h0 : IsWeightedHomogeneous weights (X 0 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 0
    have h1 : IsWeightedHomogeneous weights (X 1 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 1
    have h2 : IsWeightedHomogeneous weights (X 2 : MvPolynomial (Fin 4) k) 1 :=
      isWeightedHomogeneous_X (R := k) weights 2
    have h3 : IsWeightedHomogeneous weights (X 3 : MvPolynomial (Fin 4) k) 2 :=
      isWeightedHomogeneous_X (R := k) weights 3
    have c (r : k) := isWeightedHomogeneous_C weights r
    have hn1 := ((h0.pow 3).mul h2).add (((c (x 0)).mul (h0.pow 3)).mul (h2))
    have hn2 := (hn1).add ((((c (x 1)).mul (h0.pow 2)).mul (h1)).mul (h2))
    have hn3 := (hn2).add ((((c (x 2)).mul (h0)).mul (h1.pow 2)).mul (h2))
    have hn4 := (hn3).add (((c (x 3)).mul (h1.pow 3)).mul (h2))
    have hn5 := (hn4).add (((c (x 4)).mul (h0.pow 2)).mul (h2.pow 2))
    have hn6 := (hn5).add ((((c (x 5)).mul (h0)).mul (h1)).mul (h2.pow 2))
    have hn7 := (hn6).add (((c (x 6)).mul (h1.pow 2)).mul (h2.pow 2))
    have hn8 := (hn7).add (((c (x 7)).mul (h0)).mul (h2.pow 3))
    have hn9 := (hn8).add (((c (x 8)).mul (h1)).mul (h2.pow 3))
    have hn10 := (hn9).add ((c (x 9)).mul (h2.pow 4))
    have hb0 := (hn10).add (h1.pow 4)
    have hb1 := (hb0).add ((c (x 10)).mul (h0.pow 4))
    have hb2 := (hb1).add (((c (x 11)).mul (h0.pow 3)).mul (h1))
    have hb3 := (hb2).add (((c (x 12)).mul (h0.pow 2)).mul (h1.pow 2))
    have hb4 := (hb3).add (((c (x 13)).mul (h0)).mul (h1.pow 3))
    have hb5 := (hb4).add ((c (x 14)).mul (h1.pow 4))
    exact (h3.pow 2).sub hb5

/-- On every marked field-valued member, the displayed contact quadratic determines an actual
closed projective line on its surface. -/
theorem exists_embedded_line (x : Fin 15 → k) :
    ∃ j : AlgebraicGeometry.Proj (polyGrading k 1) ⟶ (equation (coefficients x)).model,
      IsClosedImmersion j ∧ j ≫ (equation (coefficients x)).toField = projModelToSpec k 1 := by
  let a (i : Fin 15) : MvPolynomial (Fin 2) k := MvPolynomial.C (x i)
  let z := lineZ a (X 0) (X 1)
  let w := squareRoot a (X 0) (X 1)
  let v : Fin 4 → MvPolynomial (Fin 2) k := ![X 0, X 1, z, w]
  have hlin (b c : k) : ((MvPolynomial.C b * X 0 + MvPolynomial.C c * X 1 : MvPolynomial (Fin 2) k)).IsHomogeneous 1 :=
    ((isHomogeneous_C (Fin 2) b).mul (isHomogeneous_X k 0)).add ((isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X k 1))
  refine (equation (coefficients x)).exists_projectiveLine_of_binary_substitution v ?_ rfl rfl ?_
  · intro i
    fin_cases i
    · exact isHomogeneous_X k 0
    · exact isHomogeneous_X k 1
    · exact hlin (x 10) (x 11)
    · exact (((isHomogeneous_X_pow 1 2).add ((isHomogeneous_C_mul_X_pow (x 12) (0 : Fin 2) 2))).add
        (((isHomogeneous_C (Fin 2) (x 13)).mul (isHomogeneous_X k 0)).mul (isHomogeneous_X k 1))).add
        (isHomogeneous_C_mul_X_pow (x 14) 1 2)
  · have hc (i : Fin 15) : MvPolynomial.C (coefficients x i) = coefficients a i := by
      fin_cases i <;> simp [coefficients, a, map_ofNat]
    have hf := restrict_to_line a (X 0) (X 1)
    change MvPolynomial.aeval v (X 3 ^ 2 - form (fun i => MvPolynomial.C (coefficients x i)) (X 0) (X 1) (X 2)) = 0
    simp only [form, normalTerms, map_add, map_mul, map_pow, map_sub, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, hc, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one] at *
    exact sub_eq_zero.mpr hf.symm

end Quartic

end

end DelPezzo.LowDegreeIncidence
