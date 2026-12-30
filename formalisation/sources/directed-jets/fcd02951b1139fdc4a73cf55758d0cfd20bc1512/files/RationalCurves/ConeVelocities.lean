import RationalCurves.SectionsOfLift
import RationalCurves.EulerProjection

/-! Geometric criterion for the relative distribution on the punctured
cone. The projection W → Y × X need only be smooth. Both the normalized and
the homogeneous tests use sections on an affine open in W, not solely
closed points. This retains the equations on infinitesimal base changes. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open RationalCurves.Tangent
universe u
namespace RationalCurves.Projective
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {K : Type u} [Field K] {N d : ℕ} {X W Y : Scheme.{u}}
  {s : X ⟶ base K} {j : X ⟶ ProjectiveSpace N K} {hj : j ≫ proj K N = s}
  {V : X.Modules} {i : V ⟶ dualSheaf (Omega s)}
  {A : (ProjectiveSpace N K).Opens} {B : W.Opens} {U : X.Opens} {l : Fin (N+1)}
  {t : Y ⟶ base K} (p : W ⟶ Limits.pullback t s)
  [Smooth t] [Smooth s] [Smooth p] [V.IsCoherent] [Mono i] [IsClosedImmersion j]
  (D : BoundedSystem s j hj i)
  (ha : IsAffineOpen A) (hl : A ≤ Projective.D K l) (hb : IsAffineOpen B)
  (a : B ≤ right t s p ⁻¹ᵁ (j ⁻¹ᵁ A)) (C : Pfaffian.SplitFrame i U d) (hU : j ⁻¹ᵁ A ≤ U)

include ha hb C hU

theorem BoundedSystem.normalized_criterion (z : Γ(fields (left t s p),B)) :
    let ρ := coordRing (right t s p ≫ j) a hl
    let x := fun b => ρ (ratio K l b)
    (∃ u, (incl t s p i).app B u = z) ↔
      ∀ m, (D.polynomial m).value (ρ.comp (scalarOn K l)) x (fun b => velocity z (x b)) = 0 := by
  have := Omega_isFiniteType s
  have := isLocallyFree_omega_of_smooth s
  have : V.IsQuasicoherent := IsCoherent.quasicoherent
  intro ρ x
  rw [section_of_lift, D.field_on_chart (right t s p) a ha hl C hU hb]
  exact forall_congr' fun m => iff_of_eq (congrArg (· = 0)
    (normalized_value hj p a z hl (D.polynomial m)))

theorem BoundedSystem.homogeneous_criterion (z : Γ(fields (left t s p),B))
    (w : Fin (N+1) → Γ(W,B)) (unit : IsUnit (w l))
    (hw : ∀ b, w b = w l * coordRing (right t s p ≫ j) a hl (ratio K l b)) :
    (∃ u, (incl t s p i).app B u = z) ↔
      ∀ m, (D.polynomial m).value
        ((coordRing (right t s p ≫ j) a hl).comp (scalarOn K l)) w
        (fun b => velocity z (w b)) = 0 := by
  refine (D.normalized_criterion p ha hl hb a C hU z).trans ?_
  exact forall_congr' fun m =>
    ((D.polynomial m).normalized_iff _ _ w _ unit hw (velocity z) (velocity_mul z)).symm

end
end RationalCurves.Projective
