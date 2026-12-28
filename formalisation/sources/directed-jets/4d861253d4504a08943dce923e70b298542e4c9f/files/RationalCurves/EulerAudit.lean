import RationalCurves.ChartFibres

/-! Independent chart and fibre checks for the twisted Euler generators. -/

open AlgebraicGeometry CategoryTheory TensorProduct MvPolynomial Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] {N n : ℕ}

theorem Projective.polynomial_checked
    (w : projectiveSpaceTwist K N (-((n+1 : ℕ) : ℤ)) ⟶
      Omega (ProjectiveSpace N K ↘ Spec (CommRingCat.of K))) :
    ∃ (c : Fin (N+1) → MvPolynomial (Fin (N+1)) K) (hc : ∀ a, (c a).IsHomogeneous n),
      (∑ a, X a * c a) = 0 ∧ ∀ l : Fin (N+1),
      ∑ a, Projective.divided l (c a) (hc a) •
        (Omega.universalDerivation (ProjectiveSpace N K ↘ Spec (CommRingCat.of K))).d
          (X := op (Projective.D K l)) (Projective.ratio K l a) =
        w.app _ (Projective.inverseFrame K (n+1) l) := by
  obtain ⟨p,h⟩ := Projective.represent (e := n) w
  exact ⟨p.coeff,p.homogeneous,p.euler,h⟩

variable {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of K)}
  {j : Y ⟶ ProjectiveSpace N K} [IsClosedImmersion j]
  {hj : j ≫ (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) = q}
  {V : Y.Modules} [V.IsCoherent] {i : V ⟶ dualSheaf (Omega q)}

theorem Projective.fibre_checked (B : Projective.BoundedSystem q j hj i)
    {U : Y.Opens} {r : ℕ} (F : Pfaffian.SplitFrame i U r)
    {A : (ProjectiveSpace N K).Opens} (ha : IsAffineOpen A)
    {l : Fin (N+1)} (h : A ≤ Projective.D K l) (hu : j ⁻¹ᵁ A ≤ U)
    (R : Type*) [CommRing R] [Algebra Γ(ProjectiveSpace N K,A) R] :
    let p := (ProjectiveSpace N K ↘ Spec (CommRingCat.of K))
    let f := (Projective.linearSections (Omega.squareToPushforward p q j (𝟙 _)
      (by dsimp [p]; rw [hj, Category.comp_id]) ≫
      (pushforward j).map (Pfaffian.transpose i)) A).baseChange R
    let v := fun a => (1 : R) ⊗ₜ[Γ(ProjectiveSpace N K,A)]
      ((Omega p).res h (∑ b, Projective.divided l ((B.polynomial a).coeff b)
        ((B.polynomial a).homogeneous b) •
        (Omega.universalDerivation p).d (X := op (Projective.D K l)) (Projective.ratio K l b)))
    (∀ x, f x = 0 ↔ ∃ c : Fin B.count → R, ∑ a, c a • v a = x) ∧
      (∀ y, ∃ x, f x = y) := by
  obtain ⟨hex,hs⟩ := B.evaluated ha h F hu R
  refine ⟨fun x => ?_,hs⟩
  rw [← Submodule.mem_span_range_iff_exists_fun R, ← Finsupp.range_linearCombination]
  exact hex x

#check Projective.represent
#check Projective.polynomial_checked
#check Pfaffian.restriction_surjective
#check Projective.BoundedSystem.evaluated
#check Projective.fibre_checked
#print axioms Projective.strip_coordinate
#print axioms Projective.coordinate_nonzero
#print axioms Projective.two_denominators
#print axioms Projective.polynomial_tuple
#print axioms Projective.fractionLinear
#print axioms Projective.fractionDerivative
#print axioms Projective.fractionDerivative_on_ring
#print axioms Projective.partialAt
#print axioms Projective.partial_X
#print axioms Projective.normalized_partial
#print axioms Projective.chart_spanning
#print axioms Projective.chart_normalize
#print axioms Projective.evaluateLinear
#print axioms Projective.evaluateLinear_d
#print axioms Projective.chart_descent
#print axioms Projective.originPrime
#print axioms Projective.origin_mem
#print axioms Projective.z_ne
#print axioms Projective.primeValue
#print axioms Projective.primeUnits
#print axioms Projective.atPrime
#print axioms Projective.atPrime_res
#print axioms Projective.divided
#print axioms Projective.divided_value
#print axioms Projective.atPrime_divided
#print axioms Projective.chart_fraction
#print axioms Projective.atPrime_injective
#print axioms Projective.ratio
#print axioms Projective.ratio_eval
#print axioms Projective.ratio_self
#print axioms Projective.fromDegreeZero
#print axioms Projective.fromDegreeZero_spec
#print axioms Projective.fromDegreeZero_val
#print axioms Projective.base_pullback
#print axioms Projective.eval_constant
#print axioms Projective.chartMap
#print axioms Projective.chartMap_surj
#print axioms Projective.chartMap_variable
#print axioms Projective.chartMap_constant
#print axioms Projective.diff
#print axioms Projective.diff_res
#print axioms Projective.chart_expansion
#print axioms Projective.kills_constants
#print axioms Projective.testForm
#print axioms Projective.testForm_d
#print axioms Projective.testForm_coordinate
#print axioms Projective.unique_expansion
#print axioms Projective.power_avoids
#print axioms Projective.inverseFrame
#print axioms Projective.inverseFrame_basis
#print axioms Projective.negValue
#print axioms Projective.negValue_smul
#print axioms Projective.negValue_frame
#print axioms Projective.negFrame_scale
#print axioms Projective.intersection_affine
#print axioms Projective.chartForm
#print axioms Projective.chart_transition
#print axioms Projective.represent
#print axioms Pfaffian.affine_generation
#print axioms Pfaffian.affine_kernel
#print axioms Pfaffian.differential_smul
#print axioms Pfaffian.differential_surjective
#print axioms Pfaffian.SplitFrame.duality
#print axioms Pfaffian.SplitFrame.lift
#print axioms Pfaffian.SplitFrame.lift_spec
#print axioms Pfaffian.SplitFrame.surjective
#print axioms Pfaffian.restriction_surjective
#print axioms Projective.expression
#print axioms Projective.represent_pos
#print axioms Projective.BoundedSystem.polynomial
#print axioms Projective.BoundedSystem.chart_formula
#print axioms Projective.BoundedSystem.affine_exact
#print axioms Projective.linearSections
#print axioms Projective.change_kernel
#print axioms Projective.BoundedSystem.evaluated
#print axioms Projective.polynomial_checked
#print axioms Projective.fibre_checked

end
end RationalCurves
