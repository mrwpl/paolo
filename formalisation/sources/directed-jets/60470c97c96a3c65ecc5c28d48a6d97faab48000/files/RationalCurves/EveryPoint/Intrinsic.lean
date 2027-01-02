import RationalCurves.SmoothDimension
import RationalCurves.EveryPoint.SeparableImage
import RationalCurves.DirectedImage
import RationalCurves.ImageDirection

/-! Test the tangent of the image itself. Even in positive
characteristic, we exhibit an actual nonzero direction on the image
instead of differentiating a possibly inseparable parametrization. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Intersection
open scoped AlgebraicGeometry
universe u
namespace RationalCurves
open Cone
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4600

namespace EveryPoint
open Extension Data.Chart Pfaffian
variable {K : Type u} [Field K] {X W : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [W.Over (Spec (CommRingCat.of K))]
    {V : X.Modules} (i : V ⟶ Tangent.fields (overField K X))

theorem nonzero_direction (Z : IntegralCurve K X)
    (hz : IsRational K Z) {U : X.Opens} (ha : IsAffineOpen U)
    (hx : Z.ι (genericPoint Z.carrier) ∈ U) :
    letI := (constantsAt K Z.carrier).toAlgebra
    ∃ (D : Derivation K Z.carrier.functionField Z.carrier.functionField)
      (a : Γ(X,U)), D (atGeneric Z.ι U hx a) ≠ 0 := by
  letI := (constantsAt K Z.carrier).toAlgebra
  obtain ⟨e,he⟩ := hz
  obtain ⟨D,x,hx'⟩ := rational_direction (K := K) e he
  letI : Nonempty (Z.ι ⁻¹ᵁ U) := ⟨⟨genericPoint Z.carrier,hx⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen Z.carrier _ (ha.preimage Z.ι)
  obtain ⟨b,hb⟩ := detect Γ(Z.carrier,Z.ι ⁻¹ᵁ U) D hx'
  obtain ⟨a,ha'⟩ := Z.ι.app_surjective U ha b
  rw [← ha'] at hb
  exact ⟨D,a,hb⟩

variable [IsIntegral X] [Smooth (overField K X)]

theorem regular_chart {x : X} (hx : x ∈ regular i) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧ U ≤ regular i ∧
      ∃ n r : ℕ, Nonempty (SplitFrame i U r) ∧
        Nonempty (BundleFrame (Omega (overField K X)) U (Fin n)) := by
  rw [Pfaffian.regular,TopologicalSpace.Opens.mem_iSup] at hx
  obtain ⟨r,hr⟩ := hx
  obtain ⟨A,ha,⟨c⟩⟩ := mem_split.mp hr
  have := smooth_dimension (overField K X)
  obtain ⟨B,hb,⟨b⟩⟩ := omegaRank (overField K X)
    (rankAtStalk (Omega (overField K X)) (genericPoint X)) x
  obtain ⟨U,hU,hx,h⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ A ⊓ B from ⟨ha,hb⟩)
  have j : U ≤ A := h.trans inf_le_left
  exact ⟨U,hU,hx,j.trans ((split_le c).trans (le_iSup (splitOpen i) r)),_,r,
    ⟨c.restrict j⟩,⟨b.restrict (h.trans inf_le_right)⟩⟩

theorem image_direction (C : IntegralCurve K W) (Z : IntegralCurve K X)
    (hz : IsRational K Z)
    (π : C.carrier ⟶ Z.carrier) [IsDominant π]
    (hπ : π ≫ overField K Z.carrier = overField K C.carrier)
    (a : C.carrier ⟶ X) (e : π ≫ Z.ι = a)
    (x : X) (hx : x ∈ regular i) (hm : x ∈ Set.range a)
    (hc : CharZero K ∨ IsIso i)
    (H : CharZero K → ∀ U : X.Opens, IsAffineOpen U →
      ∀ ha : a (genericPoint C.carrier) ∈ U,
      letI := (constantsAt K C.carrier).toAlgebra
      ∀ δ : Derivation K C.carrier.functionField C.carrier.functionField, Kills i (atGeneric a U ha) δ) :
    TangentAtGeneric i Z := by
  subst a
  obtain ⟨U,hU,hxU,hr,n,r,⟨c⟩,⟨b⟩⟩ := regular_chart i hx
  obtain ⟨y,rfl⟩ := hm
  have ha : Z.ι (genericPoint Z.carrier) ∈ U :=
    (genericPoint_specializes (π y)).mem_open (Z.ι ⁻¹ᵁ U).2 hxU
  have ha' : (π ≫ Z.ι) (genericPoint C.carrier) ∈ U :=
    (genericPoint_specializes y).mem_open ((π ≫ Z.ι) ⁻¹ᵁ U).2 hxU
  letI := (constantsAt K Z.carrier).toAlgebra
  letI := (constantsAt K C.carrier).toAlgebra
  have hk := atGeneric_field (K := K) Z.ι rfl U ha
  refine ⟨U,hU,hr,ha,nonzero_direction Z hz hU ha,?_⟩
  intro D
  rcases hc with h | h
  · obtain ⟨δ,hδ⟩ := extend_image C Z π hπ D
    apply in_fields hU c (atGeneric Z.ι U ha) hk D
    apply kills_down (Scheme.dominantFunctionFieldMap π).hom _ D δ hδ
    rw [atGeneric_dominant π Z.ι U ha ha']
    exact H h U hU ha' δ
  · exact in_full hU c b (atGeneric Z.ι U ha) hk D

end EveryPoint
end
end RationalCurves
