import RationalCurves.ConeSection
import RationalCurves.HomogeneousPullback

/-! Actual tautological coordinates of the twisted cone on a chart. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  {N δ : ℕ} {e : ProjectiveEmbedding K X N} (E : EmbeddingEquations K e δ)

abbrev parameter := puncturedConeToProduct.base e E (M e) E.deg_pos
abbrev fibreLine := (Scheme.Modules.pullback (parameter E)).obj (M e)
abbrev tupleSection : Fin (N+1) → Γ(fibreLine E,⊤) :=
  puncturedConeToProduct.coord e E (M e) E.deg_pos

theorem parameter_left : parameter E = π₁ E := (over_X E).symm

theorem tuple_nonvanishing (x : punctured E) :
    ∃ b, ¬ IsZeroAt (tupleSection E b) x :=
  puncturedConeToProduct.coord_nowhereZero e E (M e) E.deg_pos x

theorem projectivize_tuple :
    letI := puncturedConeToProduct.overK e E (M e) E.deg_pos
    π₂ E ≫ e.emb = projectivizationMorphism (k := K) (fibreLine E)
      (tupleSection E) (tuple_nonvanishing E) := by
  letI := puncturedConeToProduct.overK e E (M e) E.deg_pos
  unfold π₂ τ puncturedConeToProduct
  rw [Limits.pullback.lift_snd]
  exact IsClosedImmersion.lift_fac _ _ _

theorem scale_tuple {B : (punctured E).Opens} {v : Γ(fibreLine E,B)}
    (hv : IsFrame (fibreLine E) B v)
    {A : (ProjectiveSpace N K).Opens} {l : Fin (N+1)}
    (a : B ≤ π₂ E ⁻¹ᵁ (e.emb ⁻¹ᵁ A)) (hl : A ≤ Projective.D K l) :
    let w := Projective.inFrame hv (tupleSection E)
    IsUnit (w l) ∧
      ∀ b, w b = w l * Projective.coordRing (π₂ E ≫ e.emb) a hl (Projective.ratio K l b) := by
  letI := puncturedConeToProduct.overK e E (M e) E.deg_pos
  exact Projective.coordinate_scale hv (tupleSection E) (tuple_nonvanishing E)
    (π₂ E ≫ e.emb) (projectivize_tuple E) a hl

end
end RationalCurves.Cone
