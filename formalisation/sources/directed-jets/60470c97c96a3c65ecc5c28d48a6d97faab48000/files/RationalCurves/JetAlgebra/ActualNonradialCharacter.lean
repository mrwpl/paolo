import RationalCurves.JetAlgebra.AffineJetFieldMap
import RationalCurves.JetAlgebra.NonradialCharacter

/-! Field-valued characters of the actual nonradial jet locus at a closed
curve point. The original field map, high-ideal vanishing, radial
nonvanishing and exact base kernel are retained. The resulting affine
base point is proved to be the original closed point. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

theorem affine_point_eq_of_closed_kernel {K : Type u} [Field K] {Y : Scheme.{u}}
    (V : Y.affineOpens) (c : Y) (hcV : c ∈ V.1) (hc : IsClosed ({c} : Set Y))
    (α : Γ(Y,V.1) →+* K)
    (hker : RingHom.ker α = (V.2.primeIdealOf ⟨c,hcV⟩).asIdeal) :
    ∀ x : AffinePoint.space K, AffinePoint.point V.2 α x = c := by
  intro x
  refine RationalCurves.Specialize.centre V.2 c hcV hc α ?_ x
  intro b hb
  let p := V.2.primeIdealOf ⟨c,hcV⟩
  have hmem : b ∈ p.asIdeal := by
    classical
    by_contra hz
    have hm : V.2.fromSpec p ∈ Y.basicOpen b := by
      change p ∈ V.2.fromSpec ⁻¹ᵁ Y.basicOpen b
      rw [V.2.fromSpec_preimage_basicOpen]
      exact hz
    have he : V.2.fromSpec p = c := V.2.fromSpec_primeIdealOf ⟨c,hcV⟩
    exact hb (he ▸ hm)
  change b ∈ RingHom.ker α
  rw [hker]
  exact hmem

theorem fullNonradial_character_at_closed {K : Type u} [Field K] [IsAlgClosed K]
    (X : SmoothProjectiveVariety K) (C : SmoothProjectiveCurve K)
    (f : C.toScheme ⟶ X.toScheme) (U : X.toScheme.affineOpens) (V : C.toScheme.affineOpens)
    (hf : V.1 ≤ f ⁻¹ᵁ U.1) {a : Γ(fullConeLine X,U.1)} (ha : IsFrame (fullConeLine X) U.1 a)
    (k b : ℕ) (c : C.toScheme) (hcV : c ∈ V.1) (hc : IsClosed ({c} : Set C.toScheme))
    (him : V.2.primeIdealOf ⟨c,hcV⟩ ∈ fullAffineNonradialImage X C f U V hf ha k b) :
    ∃ β : fullAffineJetRing X C f V k →+* K,
      β.comp (fullAffineJetFieldMap X C f V k) = RingHom.id K ∧
      fullAffineHighIdeal X C f U V hf ha k b ≤ RingHom.ker β ∧
      ¬fullAffineRadialIdeal X C f U V hf ha k b ≤ RingHom.ker β ∧
      RingHom.ker (β.comp (fullAffineJetBaseMap X C f V k)) =
        (V.2.primeIdealOf ⟨c,hcV⟩).asIdeal ∧
      ∀ x : AffinePoint.space K,
        AffinePoint.point V.2 (β.comp (fullAffineJetBaseMap X C f V k)) x = c := by
  letI := relativeJetScheme.sectionsAlgebra (fullTwistedCone X C f) V.1
  letI : Algebra.FinitePresentation Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k) :=
    fullAffineJet_finitePresentation X C f U V hf ha k
  letI : Algebra.FiniteType Γ(C.toScheme,V.1) (fullAffineJetRing X C f V k) :=
    Algebra.FiniteType.of_finitePresentation
  have hρ : (fullAffineJetBaseMap X C f V k).FiniteType :=
    RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨P,hP,hbase⟩ := him
  obtain ⟨β,hβ,hI,hJ,hker⟩ := nonradial_character_above_maximal
    (Cone.fieldOn K V.1) (fullAffineJetBaseMap X C f V k)
    (RationalCurves.Specialize.finite (Y := C.toScheme) (A := V.1) V.2 K) hρ
    (fullAffineHighIdeal X C f U V hf ha k b) (fullAffineRadialIdeal X C f U V hf ha k b)
    (V.2.primeIdealOf ⟨c,hcV⟩) (V.2.primeIdealOf_isMaximal_of_isClosed ⟨c,hcV⟩ hc) P hP hbase
  exact ⟨β,hβ,hI,hJ,hker,affine_point_eq_of_closed_kernel V c hcV hc _ hker⟩

end
end RationalCurves.JetAlgebra
