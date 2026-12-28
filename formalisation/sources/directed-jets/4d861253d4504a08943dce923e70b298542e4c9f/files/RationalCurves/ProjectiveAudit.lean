import RationalCurves.GlobalForms

/-! Independent statement of the degree and sheaf-generation step of G01. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {K : Type u} [Field K] {N : ℕ} {Y : Scheme.{u}} [Nonempty Y]
  (q : Y ⟶ Spec (CommRingCat.of K))
  (j : Y ⟶ ProjectiveSpace N K) [IsClosedImmersion j]
  (hj : j ≫ (ProjectiveSpace N K ↘ Spec (CommRingCat.of K)) = q)
  {V : Y.Modules} [V.IsCoherent] (i : V ⟶ dualSheaf (Omega q))

theorem Projective.generation_checked :
    let p := (ProjectiveSpace N K ↘ Spec (CommRingCat.of K))
    let G := kernel ((Omega.squareToPushforward p q j (𝟙 _)
      (by dsimp [p]; rw [hj, Category.comp_id])) ≫ (pushforward j).map (Pfaffian.transpose i))
    ∃ (δ : ℕ) (_ : 0 < δ) (I : Type u) (_ : Fintype I)
      (d : I → ℕ) (g : I → MvPolynomial (Fin (N+1)) K),
      (∀ a, 0 < d a ∧ d a ≤ δ ∧ (g a).IsHomogeneous (d a) ∧
        g a ∈ projectiveVanishingIdealDeg j.ker (d a)) ∧
      Ideal.span (Set.range g) = (projectiveVanishingIdeal j.ker).toIdeal ∧
      ∃ (t : ℕ) (s : Fin t → Γ(G ⊗ projectiveSpaceTwist K N δ,⊤)),
        Epi (biproduct.desc fun a =>
          (show 𝟙_ (ProjectiveSpace N K).Modules ⟶ G ⊗ projectiveSpaceTwist K N δ
            from (unitHomEquivTop _).symm (s a))) := by
  obtain ⟨B⟩ := Projective.bounded_system q j hj i
  exact ⟨B.δ,B.pos,B.equations.indices,B.equations.finite,B.equations.deg,
    B.equations.poly,(fun a => ⟨B.equations.pos a, B.bounded a, B.equations.homogeneous j a,
      B.equations.vanishes a⟩),B.equations.generates,B.count,B.omega,B.omega_generates⟩

#check Projective.high_generators
#check Pfaffian.coherent
#check Projective.bounded_system
#check Projective.BoundedSystem.omega_generates
#check Projective.generation_checked
#print axioms Projective.coordinate_cover
#print axioms Projective.zero_piece
#print axioms Projective.finite_equations
#print axioms Projective.Equations.homogeneous
#print axioms Projective.Equations.bound
#print axioms Projective.Equations.le_bound
#print axioms Projective.high_generators
#print axioms Pfaffian.dual_factor
#print axioms Pfaffian.kernel_coherent
#print axioms Pfaffian.coherent
#print axioms Projective.bounded_system
#print axioms Projective.tensor_generates
#print axioms Projective.twistedSection
#print axioms Projective.sections_generate
#print axioms Projective.cancelTwist
#print axioms Projective.BoundedSystem.omega
#print axioms Projective.BoundedSystem.omega_generates
#print axioms Projective.BoundedSystem.oneForm
#print axioms Projective.BoundedSystem.image_formula
#print axioms Projective.generation_checked

end
end RationalCurves
