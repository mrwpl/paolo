import RationalCurves.PointsInAFrame
import RationalCurves.FrameEvaluation

/-! Equations on a point of the total space in a frame on the base.
Both directions use the ideal of the sections, without taking a radical. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u v
namespace RationalCurves
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 3200

namespace Cone
open AffinePoint
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)
  {U : X.Opens} (h : IsAffineOpen U) (v : Γ(M e,U))
  {R : Type u} [CommRing R] (α : Γ(X,U) →+* R) (x : Fin (N+1) → R)

theorem scalar_pull {Y : Scheme.{u}} [Y.Over (Spec (CommRingCat.of K))]
    {g : Y ⟶ X} (hg : g ≫ overField K X = overField K Y)
    {V : Y.Opens} (a : V ≤ g ⁻¹ᵁ U) :
    (g.appLE U V a).hom.comp (fieldOn K U) = fieldOn K V := by
  have he : (overField K X).appLE ⊤ U le_top ≫ g.appLE U V a =
      (overField K Y).appLE ⊤ V le_top := by
    rw [Scheme.Hom.appLE_comp_appLE,hg]
  exact congrArg (fun φ => φ.hom.comp (toGlobal (R := K))) he

theorem vector_scalars :
    letI : (space R).Over (Spec (CommRingCat.of K)) := ⟨point h α ≫ overField K X⟩
    fieldOn K (⊤ : (space R).Opens) = toGlobal.comp (α.comp (fieldOn K U)) := by
  letI : (space R).Over (Spec (CommRingCat.of K)) := ⟨point h α ≫ overField K X⟩
  rw [← scalar_pull (K := K) (g := point h α) rfl (lands h α)]
  exact RingHom.ext fun a => (toGlobal_point h α ((fieldOn K U) a)).symm

abbrev ideal : (tot (M e) N).left.IdealSheafData :=
  ⨆ j, Scheme.idealSheafOfSection _
    (homogeneousEquationSection (M e) N (E.F j) (E.homogeneous j))

theorem equations (hv : IsFrame (M e) U v) :
    ideal E ≤ (vector (M e) h v α x).left.ker ↔
      ∀ j, MvPolynomial.eval₂Hom (α.comp (fieldOn K U)) x (E.F j) = 0 := by
  let b := point h α
  let m := vector (M e) h v α x
  letI : (space R).Over (Spec (CommRingCat.of K)) := ⟨b ≫ overField K X⟩
  rw [ideal,iSup_le_iff]
  refine forall_congr' fun j => ?_
  rw [Scheme.idealSheafOfSection_le_ker_iff,
    ConeInverse.pullback_equation_iff (M e) N (E.F j) (E.homogeneous j) b m.left (Over.w m)]
  have hm : (Over.homMk m.left (Over.w m) : Over.mk b ⟶ tot (M e) N) = m :=
    Over.OverMorphism.ext rfl
  rw [hm]
  change evalHomogeneousAtSections _ (E.F j) (E.homogeneous j) (entry (M e) b m) = 0 ↔ _
  rw [eval_zero_iff _ _ _ (frame_on (M e) (lands h α) hv)
    (fun j => toGlobal (x j)) (vector_entry _ _ _ _ _)]
  rw [vector_scalars h α,← MvPolynomial.map_eval₂Hom, ← map_zero (toGlobal (R := R))]
  exact (toGlobal_inj (R := R)).eq_iff

end Cone
end
end RationalCurves
