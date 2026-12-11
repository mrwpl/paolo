import FanoThreefolds.PanelEGenusThreeImage

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.LowGenus

attribute [local instance] MvPolynomial.gradedAlgebra recognitionDivisorInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

/-- Hilbert–Euler polynomial in every integral twist of the actual supplied
quadric. The four sample values come from the exact quadratic equation. -/
theorem quadricTwistEuler {k : Type u} [Field k] {Q : Scheme.{u}}
    (i : Q ⟶ AlgebraicGeometry.Proj (polyGrading k 4)) [IsClosedImmersion i]
    (F : polyGrading k 4 2) (nz : F.val ≠ 0) (eqn : i.ker = PanelG.quadricThreefoldIdeal k F)
    (dim : topologicalKrullDim Q = 3) (n : ℤ) :
    6 * embeddedTwistEuler i n = (n+1)*(n+2)*(2*n+3) := by
  let D := fourSpaceEquationIdeal F
  let g := D.subschemeι
  let s := g ≫ projToSpecCoeff k 4
  let H := restrictedTwist g 1
  obtain ⟨e,he⟩ := presentation_of_kernel i D eqn
  have dimD := (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans dim
  letI : Stacks.Ample.IsInvertibleModule _ H := doubleQuadricTwistInvertible g 1
  obtain ⟨p,deg,values,_⟩ := tensorEulerPolynomialWithDegree s 3 dimD H
  have degree := Polynomial.natDegree_le_iff_degree_le.mpr deg
  have expand (x : ℚ) :
      p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2 + p.coeff 3*x^3 := by
    rw [Polynomial.eval_eq_sum_range' (n := 4) (by omega : p.natDegree < 4) x]
    simp [Finset.sum_range_succ]
  have polynomial (t : ℤ) : p.eval (t : ℚ) = (embeddedTwistEuler g t : ℚ) := by
    let N := Stacks.SheafOfModules.Invertible.tensorPower D.subscheme.presheaf D.subscheme.ringCatSheaf.2 H t
    let iso : N ≅ restrictedTwist g t := Stacks.PowerFamilyBridge.tensorPowerModuleIso D.subscheme H t ≪≫
      (restrictedTwistIsoPolarizationPower g H (Iso.refl _) t).symm
    exact (values t).trans (congrArg (fun z : ℤ => (z : ℚ)) (@eulerCharacteristic_eq_of_iso
      k _ D.subscheme s _ N (restrictedTwist g t) (SheafOfModules.isCoherent_of_isInvertible k s N)
      (embeddedTwist_coherent g t) iso))
  have negative (m : ℕ) : embeddedTwistEuler g (-((m+2 : ℕ) : ℤ)) =
      ((m+1).choose 4 : ℤ) - ((2+(m+1)).choose 4 : ℤ) := by
    change embeddedTwistEuler (fourSpaceEquationIdeal F).subschemeι _ = _
    rw [equationTwistEuler_sub F nz, show -((m+2 : ℕ) : ℤ) - (2 : ℕ) = -(((2+m)+2 : ℕ) : ℤ) by omega,
      fourSpace_inverseTwist_euler k m, fourSpace_inverseTwist_euler k (2+m), Nat.add_assoc]
  have sample (m : ℕ) := (expand ((-((m+2 : ℕ) : ℤ)) : ℚ)).symm.trans
    ((polynomial (-((m+2 : ℕ) : ℤ))).trans (congrArg (fun z : ℤ => (z : ℚ)) (negative m)))
  have a := sample 0
  have b := sample 1
  have c := sample 2
  have d := sample 3
  norm_num [Nat.choose] at a b c d
  have c₀ : p.coeff 0 = 1 := by linarith
  have c₁ : p.coeff 1 = 13/6 := by linarith
  have c₂ : p.coeff 2 = 3/2 := by linarith
  have c₃ : p.coeff 3 = 1/3 := by linarith
  rw [embeddedTwistEuler_eq_of_overIso e g i he]
  have formula : 6 * (embeddedTwistEuler g n : ℚ) = (n+1 : ℚ)*(n+2)*(2*n+3) := by
    rw [← polynomial n,expand,c₀,c₁,c₂,c₃]
    ring
  exact_mod_cast formula

end FanoThreefolds.PanelE.LowGenus
