import RationalCurves.JetAlgebra.GradedRadialSurjectivity

/-! Every section of the finite trivial radial weight target has an actual
weight-m jet-section preimage on a frame/unit-entry affine chart. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {K : Type u} [Field K]

def fullRadialWeightPolynomial (C : SmoothProjectiveCurve K) (b m : ℕ) (V : C.toScheme.affineOpens)
    (y : Γ(fullRadialWeightPiece C b m,V.1)) : MvPolynomial (Fin b) Γ(C.toScheme,V.1) :=
  letI := fullRadialWeightFintype b m
  ∑ d : weightedMonomials (fun q : Fin b => q.val+1) m,
    MvPolynomial.monomial d.1 (show Γ(C.toScheme,V.1) from (fullRadialWeightProjection C b m d).app V.1 y)

theorem fullRadialWeightPolynomial_homogeneous (C : SmoothProjectiveCurve K) (b m : ℕ)
    (V : C.toScheme.affineOpens) (y : Γ(fullRadialWeightPiece C b m,V.1)) :
    (fullRadialWeightPolynomial C b m V y).IsWeightedHomogeneous (fun q : Fin b => q.val+1) m := by
  letI := fullRadialWeightFintype b m
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro d _
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ d.2

theorem fullRadialWeightPolynomial_coeff (C : SmoothProjectiveCurve K) (b m : ℕ)
    (V : C.toScheme.affineOpens) (y : Γ(fullRadialWeightPiece C b m,V.1))
    (d : weightedMonomials (fun q : Fin b => q.val+1) m) :
    MvPolynomial.coeff d.1 (fullRadialWeightPolynomial C b m V y) =
      (show Γ(C.toScheme,V.1) from (fullRadialWeightProjection C b m d).app V.1 y) := by
  classical
  letI := fullRadialWeightFintype b m
  rw [fullRadialWeightPolynomial,MvPolynomial.coeff_sum,Finset.sum_eq_single d]
  · exact MvPolynomial.coeff_monomial _ _ _ |>.trans (if_pos rfl)
  · intro e _ hne
    rw [MvPolynomial.coeff_monomial,if_neg]
    intro he
    exact hne (Subtype.ext he)
  · intro hn
    exact False.elim (hn (Finset.mem_univ d))

variable (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
  (f : C.toScheme ⟶ X.toScheme) (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
  (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
  (k b m : ℕ) (hbk : b ≤ k) (j : Fin ((fullJetData X).N+1)) (u : Γ(C.toScheme,V.1))
  (hu : u * fullCurveSeedValues X C f U V hf ha j = 1)

include hf ha hbk hu in
theorem fullRadialWeightMap_affine_surjective :
    Function.Surjective ((fullRadialWeightMap X C f k b m).app V.1) := by
  intro y
  let p := fullRadialWeightPolynomial C b m V y
  obtain ⟨x,hx⟩ := fullRadialWeightSection_preimage X C f U V hf ha k b hbk j u hu m p
    (fullRadialWeightPolynomial_homogeneous C b m V y)
  refine ⟨x,?_⟩
  letI := fullRadialWeightFintype b m
  let O : C.toScheme.Modules := SheafOfModules.unit C.toScheme.ringCatSheaf
  let F : weightedMonomials (fun q : Fin b => q.val+1) m → C.toScheme.Modules := fun _ => O
  apply (biproduct_sections_bijective F V.1).injective
  funext d
  change (fullRadialWeightProjection C b m d).app V.1 ((fullRadialWeightMap X C f k b m).app V.1 x) =
    (fullRadialWeightProjection C b m d).app V.1 y
  rw [fullRadialWeightMap_component_affine]
  change MvPolynomial.coeff d.1 (fullRadialJetEval X C f V k b
    (jetLinearPiece.jetSection (fullTwistedCone X C f) (fullConeSection X C f)
      (fullConeSection_over X C f) k V m x)) = _
  rw [hx]
  exact fullRadialWeightPolynomial_coeff C b m V y d

end
end RationalCurves.JetAlgebra
