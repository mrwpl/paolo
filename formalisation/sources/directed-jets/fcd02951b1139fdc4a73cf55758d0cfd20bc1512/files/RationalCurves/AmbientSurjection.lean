import RationalCurves.AmbientKernel
import MiyaokaMori.AlgebraicGeometry.Modules.Differentials.OmegaQuasicoherent

/-! The quotient of ambient differentials for a closed immersion.
Lift functions on an affine open first, then lift their differentials and
their linear combinations. -/

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Pfaffian
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {Y P S : Scheme.{u}} (p : P ⟶ S) (q : Y ⟶ S) (j : Y ⟶ P) (hj : j ≫ p = q)

theorem differential_smul {A : P.Opens} (r : Γ(P,A)) (s : Γ(Omega p,A)) :
    (differential p q j hj).app A (r • s) =
      (j.app A).hom r • (show Γ(Omega q,j ⁻¹ᵁ A) from (differential p q j hj).app A s) :=
  Scheme.Modules.Hom.app_smul _ _ _

theorem differential_surjective [IsAffine S] [IsClosedImmersion j]
    {A : P.Opens} (hA : IsAffineOpen A) :
    Function.Surjective ((differential p q j hj).app A) := by
  let U := j ⁻¹ᵁ A
  have hU : IsAffineOpen U := hA.preimage j
  let _ := (q.appLE ⊤ U le_top).hom.toAlgebra
  let e := Omega_appIso q (isAffineOpen_top S) hU le_top
  let D := (differential p q j hj).app A
  suffices key : ∀ w : Ω[Γ(Y,U)⁄Γ(S,⊤)], ∃ v : Γ(Omega p,A), e (D v) = w by
    intro w
    obtain ⟨v,hv⟩ := key (e w)
    exact ⟨v,e.injective hv⟩
  intro w
  have hw : w ∈ Submodule.span Γ(Y,U) (Set.range (KaehlerDifferential.D Γ(S,⊤) Γ(Y,U))) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := j.app_surjective A hA a
    refine ⟨(Omega.universalDerivation p).d (X := op A) b,?_⟩
    have hd : D ((Omega.universalDerivation p).d (X := op A) b) =
        (Omega.universalDerivation q).d (X := op U) ((j.app A).hom b) :=
      Omega.squareToPushforward_app_d p q j (𝟙 S) (by rw [hj,Category.comp_id]) A b
    rw [hd]
    exact Omega_appIso_d q (isAffineOpen_top S) hU le_top _
  | zero => exact ⟨0,by rw [map_zero, map_zero]⟩
  | add _ _ _ _ hy hz =>
    obtain ⟨v,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := hz
    exact ⟨v+w, by rw [map_add, map_add]⟩
  | smul c _ _ hy =>
    obtain ⟨v,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := j.app_surjective A hA c
    refine ⟨b • v,?_⟩
    unfold D
    rw [differential_smul]
    exact e.map_smul ((j.app A).hom b) (D v)

end
end RationalCurves.Pfaffian
