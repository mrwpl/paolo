import RationalCurves.WeightedDegreeZero
import RationalCurves.AtlasOnCurve

/-! Properness over the base, verified on the trivializations of the
line. The positive degree-zero condition and finite generation are
checked before applying the absolute properness theorem. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace RationalCurves.WeightedAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} {S : X.GradedAffineAlgebra} {σ : Type u} {w : σ → ℕ}
  (P : S.WeightedPolynomialAtlas w) (hw : ∀ i, 0 < w i) (i : P.I)

include hw in
theorem proper_chart [Finite σ] : IsProper (S.projToOpen (P.chart i)) := by
  have hf := finite P i
  have hu : IsIso (CommRingCat.ofHom (S.unitZero (P.chart i))) :=
    (RingEquiv.ofBijective (S.unitZero (P.chart i)) (unit_bijective P hw i)).toCommRingCatIso.isIso_hom
  unfold Scheme.GradedAffineAlgebra.projToOpen
  infer_instance

include P hw in
theorem proper [Finite σ] : IsProper S.relativeProj.hom := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (cover P)
  intro j
  let U := P.chart j
  have hpb : IsPullback (S.projChart U) (S.projToOpen U) S.relativeProj.hom U.toOpens.ι :=
    (S.projChart_isPullback U).flip
  change IsProper (pullback.snd S.relativeProj.hom U.toOpens.ι)
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsProper) hpb.isoPullback.hom,
    hpb.isoPullback_hom_snd]
  exact proper_chart P hw j

end
end RationalCurves.WeightedAtlas

namespace RationalCurves.Ambient

variable {C : Scheme.{u}} (L : C.Modules) [L.IsLineBundle] (k r : ℕ)

theorem proper : IsProper (space L k r).hom :=
  WeightedAtlas.proper (atlas L k r) (positive k r)

end RationalCurves.Ambient
