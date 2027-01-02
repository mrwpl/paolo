import RationalCurves.EveryPoint.Mobile

/-! The equations on the generic image and variation from the
diagonal persist under the dominant composite of point blowups. -/
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4400
set_option maxHeartbeats 1600000

variable {B S W X : Scheme.{u}} [IsIntegral B] [IsIntegral S] [IsIntegral W]
    (β : S ⟶ W) [IsDominant β] (p : W ⟶ B) [IsDominant p]

theorem field_map_comp :
    Scheme.dominantFunctionFieldMap p ≫ Scheme.dominantFunctionFieldMap β =
      Scheme.dominantFunctionFieldMap (β ≫ p) := by
  apply Spec.map_injective
  rw [← cancel_mono (genericTest B),Spec.map_comp,Category.assoc,
    generic_over,generic_over,← Category.assoc,generic_over,Category.assoc]

theorem dominant_test :
    IsDominant (Spec.map (Scheme.dominantFunctionFieldMap β)) := by
  let r := (Scheme.dominantFunctionFieldMap β).hom
  constructor
  change DenseRange (PrimeSpectrum.comap r)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot r).mp r.injective]
  exact bot_le

theorem stays_moving [X.IsSeparated] (f : B ⟶ X) (g : S ⟶ X) (χ : Spec W.functionField ⟶ X)
    (hg : genericTest S ≫ g = Spec.map (Scheme.dominantFunctionFieldMap β) ≫ χ)
    (hm : χ ≠ genericTest W ≫ p ≫ f) : g ≠ (β ≫ p) ≫ f := by
  intro h
  haveI := dominant_test β
  apply hm
  apply ext_of_isDominant (Spec.map (Scheme.dominantFunctionFieldMap β))
  rw [← hg,h,← Category.assoc _ (genericTest W),generic_over]
  simp only [Category.assoc]


end
end RationalCurves.EveryPoint


open RationalCurves.EveryPoint
namespace RationalCurves.Cone.Data.Chart
open AlgebraicGeometry.Scheme.Modules
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    [V.IsCoherent] [Mono i] {d : Data i} {n r : ℕ} (A : d.Chart n r)
    {B S W : Scheme.{u}} [IsIntegral B] [IsIntegral S] [IsIntegral W]
    (β : S ⟶ W) [IsDominant β] (p : W ⟶ B) [IsDominant p]

theorem after_dominant (Q : Fin (d.N+1) → Polynomial B.functionField)
    (χ : Spec W.functionField ⟶ X) (hχ : A.PolynomialPoint p Q χ) :
    A.PolynomialPoint (β ≫ p) Q (Spec.map (Scheme.dominantFunctionFieldMap β) ≫ χ) := by
  obtain ⟨θ,δ,ht,he,h,hf⟩ := hχ
  let r := (Scheme.dominantFunctionFieldMap β).hom
  refine ⟨r.comp θ,r.comp δ,r.injective.comp ht,?_,?_,?_⟩
  · rw [RingHom.comp_assoc,he]
    exact congrArg CommRingCat.Hom.hom (field_map_comp β p)
  · rw [h]
    exact AffinePoint.change_ring _ δ r
  · intro j
    simp only [RingHom.comp_apply,hf j,map_mul]

end
end RationalCurves.Cone.Data.Chart
