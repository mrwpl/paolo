import RationalCurves.JetAlgebra.HarmonicParameterChoice
import RationalCurves.JetAlgebra.HyperplaneDegreePositive
import RationalCurves.JetAlgebra.ConstructibleDenseOpen
import RationalCurves.JetAlgebra.AffineJetConstructible

/-! A genuine nonempty open of base points admitting nonradial jets,
derived from nonconstancy and positive pulled-back tangent degree. The
jet order is delta*b for the actual chosen equations' bound. Positivity,
harmonic choice, generic nilpotence, degree bound, limit contradiction
and constructibility are proved inputs, not added endpoint assumptions.
Rational-curve realisation is still a separate obligation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Topology
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
variable {K : Type u} [Field K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullNonradial_open_of_positive [IsAlgClosed K] [CharZero K]
    [f.IsOver (Spec (CommRingCat.of K))]
    (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (hV : Nonempty V.1) (hnc : ∃ c c' : C.toScheme, f c ≠ f c')
    (hd : 0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f)) :
    ∃ b : ℕ, 0 < b ∧ ∃ W : TopologicalSpace.Opens (PrimeSpectrum Γ(C.toScheme,V.1)),
      (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))).Nonempty ∧
        (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))) ⊆
        fullAffineNonradialImage X C f U V hf ha ((fullJetData X).system.δ*b) b := by
  letI : Nonempty V.1 := hV
  have hA := fullCurveLine_degree_positive C X f hnc
  have hcone : 0 < VectorBundle.degree (fullConeVectorBundle X C f) := by
    rw [fullCone_degree]
    exact hd
  obtain ⟨b,hb,he⟩ := exists_dense_nonradial_jet_order X C f U V hf ha
    (fullJetData X).system.δ (fullJetData X).system.pos hV hA hcone
  have hc := fullAffineNonradialImage_constructible X C f U V hf ha ((fullJetData X).system.δ*b) b
  obtain ⟨W,hW,hn,hWS⟩ := dense_constructible_contains_open hc (dense_iff_closure_eq.mpr he)
  exact ⟨b,hb,⟨W,hW⟩,hn,hWS⟩

theorem exists_fullNonradial_jet_chart [IsAlgClosed K] [CharZero K]
    [f.IsOver (Spec (CommRingCat.of K))]
    (hnc : ∃ c c' : C.toScheme, f c ≠ f c')
    (hd : 0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f)) :
    ∃ (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
      (hf : V.1 ≤ f ⁻¹ᵁ U.1), Nonempty V.1 ∧
      ∃ (a : Γ(fullConeLine X,U.1)) (ha : IsFrame (fullConeLine X) U.1 a)
        (j : Fin ((fullJetData X).N+1)), fullCurveSeedValues X C f U V hf ha j = 1 ∧
        ∃ b : ℕ, 0 < b ∧ ∃ W : TopologicalSpace.Opens (PrimeSpectrum Γ(C.toScheme,V.1)),
          (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))).Nonempty ∧
            (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))) ⊆
            fullAffineNonradialImage X C f U V hf ha ((fullJetData X).system.δ*b) b := by
  obtain ⟨U,V,hf,hη,a,ha,j,hj⟩ := fullSeed_unit_charts X C f (genericPoint C.toScheme)
  have hV : Nonempty V.1 := ⟨⟨genericPoint C.toScheme,hη⟩⟩
  exact ⟨U,V,hf,hV,a,ha,j,hj,fullNonradial_open_of_positive X C f U V hf ha hV hnc hd⟩

end
end RationalCurves.JetAlgebra
