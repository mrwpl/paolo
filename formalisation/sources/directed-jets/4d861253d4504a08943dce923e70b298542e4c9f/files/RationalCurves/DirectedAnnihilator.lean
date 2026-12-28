import RationalCurves.LiftCovectors
import RationalCurves.CovectorProjection

/-! An infinitesimal direction lies in the lift precisely when it
annihilates the pullbacks of the covectors annihilating V. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace BundleFrame
variable {W : Scheme.{u}} {T : W.Modules} {A : W.Opens} {n : ℕ}

theorem realize (F : BundleFrame T A (Fin n)) (u : Γ(T,A) →ₗ[Γ(W,A)] Γ(W,A)) :
    ∃ z : Γ(dualSheaf T,A), ∀ y, dualPair z le_rfl y = u y := by
  refine ⟨∑ j, u (F.basis A le_rfl j) • F.covector j, fun y => ?_⟩
  change pairing y _ = _
  have e (j : Fin n) : pairing y (F.covector j) = (F.basis A le_rfl).repr y j := rfl
  rw [map_sum,EtaleChart.evaluate_basis (RingHom.id _) (F.basis A le_rfl) u y]
  simp only [_root_.map_smul,smul_eq_mul,e,RingHom.id_apply,mul_comm]

end BundleFrame

namespace Tangent

variable {X B S W : Scheme.{u}} (t : B ⟶ S) (s : X ⟶ S)
  (p : W ⟶ Limits.pullback t s) {A : W.Opens} {U : X.Opens}
  (a : A ≤ right t s p ⁻¹ᵁ U)

variable [Smooth t] [Smooth s] [Smooth p]
  {V : X.Modules} [V.IsQuasicoherent] {i : V ⟶ fields s} [Mono i]
  {r n m l : ℕ} (F : Pfaffian.SplitFrame i U r)
  (b : BundleFrame (Omega s) U (Fin n)) (hU : IsAffineOpen U)
  {σ : B ⟶ W} (c : EtaleChart.Coordinates (left t s p) σ (incl t s p i) m l)
  (h : c.domain ≤ right t s p ⁻¹ᵁ U)

include F hU in
theorem field_test (z : Γ(fields (left t s p),c.domain)) :
    (∃ v, (incl t s p i).app c.domain v = z) ↔
    ∀ x, (Pfaffian.transpose i).app U x = 0 →
      dualPair z le_rfl (onForms t s p h x) = 0 := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  rw [section_of_lift, field_iff (right t s p) h F le_rfl hU c.affine]
  simp only [evaluate_rel]

include F b hU in
theorem directed_test {R : Type v} [CommRing R] {α : Γ(W,c.domain) →+* R}
    (z : Γ(Omega (left t s p),c.domain) →ₛₗ[α] R) :
    c.Directed z ↔ ∀ x, (Pfaffian.transpose i).app U x = 0 →
      z (onForms t s p h x) = 0 := by
  rw [c.kills]
  constructor
  · intro hz x hx
    exact hz _ fun v => (field_test t s p F hU c h _).mp ⟨v,rfl⟩ x hx
  · intro hz y hy
    obtain ⟨l,hl⟩ := lift_coordinate t s p h c.affine b
    refine Transport.transfer (onForms t s p h) (b.basis U le_rfl) F.residual l hl
      c.basis z (fun _ => hz _ (F.residual_zero _)) y ?_
    intro u hu
    obtain ⟨z',ez⟩ := c.forms.realize u
    have he : ∃ v, (incl t s p i).app c.domain v = z' := by
      apply (field_test t s p F hU c h _).mpr
      intro x hx
      rw [ez]
      exact hu x ((F.residual_fixed x).mpr hx)
    obtain ⟨v,rfl⟩ := he
    rw [← ez,hy]

end Tangent
end
end RationalCurves
