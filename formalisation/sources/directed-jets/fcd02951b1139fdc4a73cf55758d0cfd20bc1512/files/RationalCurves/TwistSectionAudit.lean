import RationalCurves.AtlasTwistSections

/-! The literal free-weight chart and ambient chart section statements. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 3400
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem free_polynomials (R : Type u) [CommRing R] [IsDomain R]
    (k r ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ) :
    let G := MvPolynomial.weightedHomogeneousSubmodule R
      (fun b : Fin k × Fin (r+1) => b.1.val + 1)
    ∀ s : Γ(Proj.twist G ((ℓ * k.factorial : ℕ) : ℤ),⊤),
      ∃! a : G (ℓ * k.factorial), Proj.twistSection G a.1 a.2 = s := by
  intro G s
  have h := ProjectiveSections.polynomial G (r := r+1) (R := R) hk (RingEquiv.refl _)
    (fun _ _ => Iff.rfl) (dvd_mul_left k.factorial ℓ) (Nat.mul_pos hl (Nat.factorial_pos _))
  obtain ⟨a,ha⟩ := h.2 s
  exact ⟨a,ha,fun b hb => h.1 (hb.trans ha.symm)⟩

theorem ambient_polynomials {C : Scheme.{u}} [IsIntegral C] (L : C.Modules)
    [L.IsLineBundle] {U : C.Opens} (ha : IsAffineOpen U) [Nonempty U]
    (x : Γ(L,U)) (hx : IsFrame L U x) (k r ℓ : ℕ) (hk : 2 ≤ k) (hl : 0 < ℓ) :
    let S := Scheme.weightedSymAlgebra (Ambient.blocks L k (r+1))
    ∀ s : Γ(Proj.twist (S.sectionsGrading U) ((ℓ * k.factorial : ℕ) : ℤ),⊤),
      ∃! a : S.sectionsGrading U (ℓ * k.factorial),
        Proj.twistSection (S.sectionsGrading U) a.1 a.2 = s := by
  intro S s
  have h := Ambient.twist_bijective k (r+1) hk hx le_rfl ha
    (dvd_mul_left k.factorial ℓ) (Nat.mul_pos hl (Nat.factorial_pos _))
  obtain ⟨a,ha⟩ := h.2 s
  exact ⟨a,ha,fun b hb => h.1 (hb.trans ha.symm)⟩

#check @free_polynomials
#check @ambient_polynomials
#print axioms free_polynomials
#print axioms ambient_polynomials
#print axioms ProjectiveSections.values
#print axioms ProjectiveSections.values_of
#print axioms ProjectiveSections.denom
#print axioms ProjectiveSections.away_value
#print axioms ProjectiveSections.fraction
#print axioms ProjectiveSections.originPrime
#print axioms ProjectiveSections.clear_denominators
#print axioms ProjectiveSections.unique
#print axioms ProjectiveSections.Separates
#print axioms ProjectiveSections.no_pole
#print axioms ProjectiveSections.separate_X
#print axioms ProjectiveSections.has_pair
#print axioms ProjectiveSections.detect
#print axioms ProjectiveSections.bijective_of_pair
#print axioms ProjectiveSections.bijective
#print axioms ProjectiveSections.polynomial
#print axioms Ambient.twist_bijective
#print axioms Cone.Data.Plot.twist_bijective

end
end RationalCurves
