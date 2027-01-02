import RationalCurves.JetAlgebra.ActualNonconstantParameter
import RationalCurves.JetAlgebra.CharactersOnCurveOpen

/-! From the original positivity hypotheses to nonconstant P1 maps
through every closed point of a genuine nonempty curve open. This uses
the actual graded-jet density/series argument and actual character
realisation. Rationality of the integral image is a separate obligation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
  (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
  (f : C.toScheme ⟶ X.toScheme) [f.IsOver (Spec (CommRingCat.of K))]

theorem fullNonconstant_parameters_on_curve_open
    (hnc : ∃ c c' : C.toScheme, f c ≠ f c')
    (hd : 0 < VectorBundle.degree ((tangentBundle X).pullback (X := C.toVariety) f)) :
    ∃ T : C.toScheme.Opens, (T : Set C.toScheme).Nonempty ∧
      ∀ c ∈ T, IsClosed ({c} : Set C.toScheme) →
        ∃ φ : ProjectiveLine K ⟶ X.toScheme,
          φ ≫ Cone.overField K X.toScheme = ProjectiveLine K ↘ Spec (CommRingCat.of K) ∧
          (∃ z z', φ z ≠ φ z') ∧ ∃ z, φ z = f c := by
  obtain ⟨U,V,hf,hV,a,ha,j,hj,b,hb,W,hW,hWI⟩ :=
    exists_fullNonradial_jet_chart X C f hnc hd
  obtain ⟨T,hT,hTV,hchars⟩ := fullNonradial_characters_on_curve_open X C f U V hf ha
    ((fullJetData X).system.δ*b) b W hW hWI
  refine ⟨T,hT,fun c hcT hc => ?_⟩
  obtain ⟨β,hβ,hI,hJ,hcentre⟩ := hchars c hcT hc
  obtain ⟨φ,hφfield,hn,q,hq⟩ := fullCharacter_nonconstant_parameter X C f U V hf ha b β hβ hI hJ
  let t₀ : AffinePoint.space K := IsLocalRing.closedPoint K
  refine ⟨φ,hφfield,hn,q t₀,?_⟩
  have he := congrArg (fun g : AffinePoint.space K ⟶ X.toScheme => g t₀) hq
  change φ (q t₀) = f (AffinePoint.point V.2
    (β.comp (fullAffineJetBaseMap X C f V ((fullJetData X).system.δ*b))) t₀) at he
  rw [hcentre] at he
  exact he

end
end RationalCurves.JetAlgebra
