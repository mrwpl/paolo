import RationalCurves.JetAlgebra.ActualNonradialCharacter
import RationalCurves.JetAlgebra.GeometricNonradialOpen

/-! Transfer the actual nonradial image open from Spec of an affine curve
chart to the curve itself. Every closed point of this genuine nonempty
open admits an actual field-valued jet character with that exact centre. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000
variable {K : Type u} [Field K] [IsAlgClosed K] (X : SmoothProjectiveVariety K)
  (C : SmoothProjectiveCurve K) (f : C.toScheme ⟶ X.toScheme)

theorem fullNonradial_characters_on_curve_open
    (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (k b : ℕ) (W : TopologicalSpace.Opens (PrimeSpectrum Γ(C.toScheme,V.1)))
    (hW : (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))).Nonempty)
    (hWI : (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))) ⊆ fullAffineNonradialImage X C f U V hf ha k b) :
    ∃ T : C.toScheme.Opens, (T : Set C.toScheme).Nonempty ∧ T ≤ V.1 ∧
      ∀ c ∈ T, IsClosed ({c} : Set C.toScheme) →
        ∃ β : fullAffineJetRing X C f V k →+* K,
          β.comp (fullAffineJetFieldMap X C f V k) = RingHom.id K ∧
          fullAffineHighIdeal X C f U V hf ha k b ≤ RingHom.ker β ∧
          ¬fullAffineRadialIdeal X C f U V hf ha k b ≤ RingHom.ker β ∧
          ∀ x : AffinePoint.space K,
            AffinePoint.point V.2 (β.comp (fullAffineJetBaseMap X C f V k)) x = c := by
  letI : IsOpenImmersion V.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec V.2
  let T : C.toScheme.Opens := V.2.fromSpec ''ᵁ W
  have hTV : T ≤ V.1 := by
    simpa only [V.2.opensRange_fromSpec] using Scheme.Hom.image_le_opensRange V.2.fromSpec W
  have hn : (T : Set C.toScheme).Nonempty := by
    obtain ⟨p,hp⟩ := hW
    change (V.2.fromSpec '' (W : Set (PrimeSpectrum Γ(C.toScheme,V.1)))).Nonempty
    exact ⟨V.2.fromSpec p,⟨p,hp,rfl⟩⟩
  refine ⟨T,hn,hTV,fun c hcT hc => ?_⟩
  have hcV := hTV hcT
  change c ∈ V.2.fromSpec '' (W : Set (PrimeSpectrum Γ(C.toScheme,V.1))) at hcT
  obtain ⟨p,hp,hpc⟩ := hcT
  have hcan : V.2.primeIdealOf ⟨c,hcV⟩ = p :=
    V.2.fromSpec.isOpenEmbedding.injective ((V.2.fromSpec_primeIdealOf _).trans hpc.symm)
  have him : V.2.primeIdealOf ⟨c,hcV⟩ ∈ fullAffineNonradialImage X C f U V hf ha k b := by
    rw [hcan]
    exact hWI hp
  obtain ⟨β,hβ,hI,hJ,hker,hpoint⟩ := fullNonradial_character_at_closed X C f U V hf ha k b c
    hcV hc him
  exact ⟨β,hβ,hI,hJ,hpoint⟩

end
end RationalCurves.JetAlgebra
