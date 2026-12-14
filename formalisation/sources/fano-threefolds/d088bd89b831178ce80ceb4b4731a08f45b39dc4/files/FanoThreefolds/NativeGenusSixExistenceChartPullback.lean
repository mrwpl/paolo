import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import StacksFrontier.RingTheory.ColimitPresentation.FinitePresentation

open AlgebraicGeometry CategoryTheory MvPolynomial
universe u
namespace FanoThreefolds.PanelE.GenusSix.Existence
noncomputable section

variable {A K σ : Type u} [CommRing A] {ι : Type*}

/-- The affine scheme of a list of equations, keeping its coefficient ring. -/
abbrev ChartAlgebra (f : ι → MvPolynomial σ A) :=
  MvPolynomial σ A ⧸ Ideal.span (Set.range f)

def chartProjection (f : ι → MvPolynomial σ A) :
    Spec (.of (ChartAlgebra f)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ChartAlgebra f)))

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- Specialization of the entire ideal along an arbitrary ring map. The two
surjections in the second pushout are the quotient maps of the chart rings. -/
theorem specializedChartPullback [CommRing K] (v : A →+* K) (f : ι → MvPolynomial σ A)
    (g : ι → MvPolynomial σ K) (specialize : ∀ i, MvPolynomial.map v (f i) = g i) :
    ∃ a : Spec (.of (ChartAlgebra g)) ⟶ Spec (.of (ChartAlgebra f)),
      IsPullback a (chartProjection g) (chartProjection f) (Spec.map (CommRingCat.ofHom v)) := by
  letI : Algebra A K := v.toAlgebra
  let I := Ideal.span (Set.range f)
  let J := Ideal.span (Set.range g)
  let u := MvPolynomial.map (σ := σ) v
  have mapped : I.map u = J := by
    dsimp only [I, J]
    rw [Ideal.map_span, ← Set.range_comp, show u ∘ f = g from funext specialize]
  have le : I ≤ J.comap u := Ideal.map_le_iff_le_comap.mp mapped.le
  let a := Ideal.quotientMap J u le
  have poly : IsPushout
      (CommRingCat.ofHom (algebraMap A (MvPolynomial σ A)))
      (CommRingCat.ofHom v) (CommRingCat.ofHom u)
      (CommRingCat.ofHom (algebraMap K (MvPolynomial σ K))) :=
    (CommRingCat.isPushout_of_isPushout A K (MvPolynomial σ A) (MvPolynomial σ K)).flip
  have quot : IsPushout
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) (CommRingCat.ofHom u)
      (CommRingCat.ofHom a) (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
    refine Stacks.ColimitPresentation.FiniteStage.isPushout_of_surjective _ _ _ _
      (CommRingCat.hom_ext (Ideal.quotientMap_comp_mk le))
      Ideal.Quotient.mk_surjective Ideal.Quotient.mk_surjective ?_
    change RingHom.ker (Ideal.Quotient.mk J) = (RingHom.ker (Ideal.Quotient.mk I)).map u
    rw [Ideal.mk_ker, Ideal.mk_ker, mapped]
  refine ⟨Spec.map (CommRingCat.ofHom a), ?_⟩
  unfold chartProjection
  apply isPullback_SpecMap_of_isPushout
  exact poly.paste_horiz quot

/-- Pull an open smooth restriction back along a morphism landing inside it. -/
theorem smoothThree_of_open_pullback {X Y T W : Scheme.{u}} {p : X ⟶ T} {q : Y ⟶ T}
    {a : W ⟶ X} {b : W ⟶ Y} (cart : IsPullback a b p q)
    (U : T.Opens) (smooth : SmoothOfRelativeDimension 3 (p ∣_ U))
    (inside : Set.range q ⊆ U) : SmoothOfRelativeDimension 3 b := by
  have h : Set.range q ⊆ Set.range U.ι := by simpa only [Scheme.Opens.range_ι] using inside
  let r := IsOpenImmersion.lift U.ι q h
  have over : r ≫ U.ι = q := IsOpenImmersion.lift_fac _ _ _
  let square := (isPullback_morphismRestrict p U).flip
  let j := square.lift a (b ≫ r) (by simpa only [Category.assoc, over] using cart.w)
  have hj : j ≫ (p ⁻¹ᵁ U).ι = a := square.lift_fst _ _ _
  have hc : j ≫ p ∣_ U = b ≫ r := square.lift_snd _ _ _
  have small : IsPullback j b (p ∣_ U) r :=
    IsPullback.of_right (h₁₂ := (p ⁻¹ᵁ U).ι) (h₂₂ := U.ι) (by rwa [hj, over]) hc square
  exact (smoothOfRelativeDimension_isStableUnderBaseChange 3).of_isPullback small smooth

/-- A geometric tuple in the chosen open has the asserted smooth affine chart,
even when the evaluation map from the parameter algebra is not surjective. -/
theorem specializedChartSmooth [Field K] (v : A →+* K) (f : ι → MvPolynomial σ A)
    (g : ι → MvPolynomial σ K) (specialize : ∀ i, MvPolynomial.map v (f i) = g i)
    (U : (Spec (.of A)).Opens) (smooth : SmoothOfRelativeDimension 3 (chartProjection f ∣_ U))
    (inside : Spec.map (CommRingCat.ofHom v) (IsLocalRing.closedPoint K) ∈ U) :
    SmoothOfRelativeDimension 3 (chartProjection g) := by
  obtain ⟨a, cart⟩ := specializedChartPullback v f g specialize
  refine smoothThree_of_open_pullback cart U smooth ?_
  rintro _ ⟨z, rfl⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
  exact inside

end
end FanoThreefolds.PanelE.GenusSix.Existence
