import RationalCurves.ConeVelocities
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.FrameLocus
import MiyaokaMori.AlgebraicGeometry.Proj.ProjectiveSpace.Stacks01ne
import MiyaokaMori.Paper.S3PositiveLine.Realization.ProjectivizationOfNowhereZeroTuple

/-! On an arbitrary subopen of the projectivization chart the actual
coordinates satisfy the hypotheses of the homogeneous velocity test.
The frame can be chosen on the base of the cone and pulled back. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Projective
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {K : Type u} [Field K] {N : ℕ} {W : Scheme.{u}}
  [W.Over (Spec (CommRingCat.of K))] {B : W.Opens} {l : Fin (N+1)}

theorem coordinate_in_twist (l b : Fin (N+1)) :
    (projectiveSpaceTwist K N 1).res (le_top : D K l ≤ ⊤)
      (projectiveSpaceCoordinate K N b) =
      ratio K l b • (projectiveSpaceTwist K N 1).res le_top
        (projectiveSpaceCoordinate K N l) := by
  have h := Stacks01ne.coordinate_res_eq_ratioSection_smul K N b l
  have e := ProjectiveSpaceOverChart.awayToSection_ratioElement_eq_ratioSection
    (R := K) N l b
  rw [Scheme.Opens.ι_appIso] at e
  rw [← e] at h
  change _ = (D K l).topIso.hom ((D K l).topIso.inv (ratio K l b)) •
    (projectiveSpaceTwist K N 1).res (le_top : D K l ≤ ⊤) (projectiveSpaceCoordinate K N l) at h
  rw [Iso.inv_hom_id_apply] at h
  exact h

theorem coordinate_in_line (M : W.Modules) [M.IsLineBundle]
    (P : Fin (N+1) → Γ(M,⊤)) (hP : ∀ x : W, ∃ j, ¬ IsZeroAt (P j) x)
    (φ : W ⟶ ProjectiveSpace N K)
    (hφ : φ = projectivizationMorphism (k := K) M P hP)
    (h : B ≤ φ ⁻¹ᵁ D K l) (b : Fin (N+1)) :
    M.res (le_top : B ≤ ⊤) (P b) =
      (φ.appLE _ _ h).hom (ratio K l b) • M.res le_top (P l) := by
  subst φ
  obtain ⟨θ,hθ⟩ := projectivizationMorphism_pullback_twist (k := K) M P hP
  rw [← hθ b, ← hθ l, ← Pfaffian.res_apply, ← Pfaffian.res_apply,
    ← Scheme.Modules.Hom.app_smul]
  exact congrArg (fun t => θ.hom.app B t) (Stacks01ne.pullback_res_eq_smul_of_res_eq_smul
    (projectivizationMorphism (k := K) M P hP)
    (projectiveSpaceTwist K N 1) (D K l) _ _ _ (coordinate_in_twist l b) B h)

def inFrame {M : W.Modules} {e : Γ(M,B)} (h : IsFrame M B e)
    (P : Fin (N+1) → Γ(M,⊤)) (b : Fin (N+1)) : Γ(W,B) :=
  h.coord le_rfl (M.res le_top (P b))

theorem coordinate_scale {M : W.Modules} [M.IsLineBundle] {e : Γ(M,B)} (h : IsFrame M B e)
    (P : Fin (N+1) → Γ(M,⊤)) (hP : ∀ x : W, ∃ j, ¬ IsZeroAt (P j) x)
    (φ : W ⟶ ProjectiveSpace N K)
    (hφ : φ = projectivizationMorphism (k := K) M P hP)
    {A : (ProjectiveSpace N K).Opens} (a : B ≤ φ ⁻¹ᵁ A) (hl : A ≤ D K l) :
    IsUnit (inFrame h P l) ∧
      ∀ b, inFrame h P b = inFrame h P l * coordRing φ a hl (ratio K l b) := by
  have hB : B ≤ φ ⁻¹ᵁ D K l := a.trans ((TopologicalSpace.Opens.map φ.base).map (homOfLE hl)).le
  constructor
  · apply IsFrame.isUnit_coord
    have hB' : B ≤ projectivizationChart P l := by
      rw [← projectivizationMorphism_preimage_basicOpen (k := K) M P hP l, ← hφ]
      exact hB
    have ht := (projectivizationChart_isFrame P l).restrict hB'
    rwa [res_res] at ht
  · intro b
    unfold inFrame
    rw [coordinate_in_line M P hP φ hφ hB, IsFrame.coord_smul, mul_comm]
    congr 1
    exact (congrArg (fun g => g.hom (ratio K l b))
      (φ.map_appLE a (homOfLE hl).op)).symm

end
end RationalCurves.Projective
