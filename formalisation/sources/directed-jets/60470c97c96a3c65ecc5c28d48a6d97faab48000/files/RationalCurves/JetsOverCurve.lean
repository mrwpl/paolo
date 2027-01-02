import RationalCurves.ComposedJetPresentation

/-! Ambient quotient on the inverse image of the regular open.
Injectivity of the open-immersion coefficient map detects vanishing. -/

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.Scheme.Modules Module
open MiyaokaMori.DualPullback
universe u
namespace RationalCurves.Cone.Data
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X Y C T : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i)
variable (n : ℕ) [SmoothOfRelativeDimension n (overField K X)]
    (hc : CharZero K ∨ IsIso i) (r k : ℕ) [NeZero k] (l : Y ⟶ X)
    (hl : ∀ y : Y, l y ∈ Pfaffian.splitOpen i r) (m : ℕ)


variable (P : d.Param n r k) (f : C ⟶ X) (j : T ⟶ C) (g : T ⟶ Y)
  (e : j ≫ f = g ≫ l)
  [IsOpenImmersion j]

def overOpen : ((Scheme.Modules.pullback f).obj (d.tensors k m)).restrict j ⟶
    (Scheme.Modules.pullback g).obj (d.directed n hc r k l hl m) :=
  ((restrictFunctorIsoPullback j).app _).hom ≫ d.here n hc r k l hl m f j g e

theorem overOpen_epi : Epi (d.overOpen n hc r k l hl m f j g e) := by
  have := d.projection_epi n hc r k l hl m
  have : (Scheme.Modules.pullback g).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (pullbackPushforwardAdjunction g)
  unfold overOpen here BaseSquare.transported
  infer_instance

theorem overOpen_zero {B : T.Opens} (a : j ''ᵁ B ≤ f ⁻¹ᵁ P.patch.c.base)
    (s : Γ((Scheme.Modules.pullback f).obj (d.tensors k m),j ''ᵁ B)) :
    (d.overOpen n hc r k l hl m f j g e).app B s = 0 ↔
      tupleMap (induced P.tuple (P.coeffs f a))
        (Ambient.pulledChart k (d.N+1) m P.patch.frame f a s).val = 0 := by
  have b := (j.preimage_image_eq B).ge
  have c : B ≤ g ⁻¹ᵁ l ⁻¹ᵁ P.patch.c.base := by
    change B ≤ (g ≫ l) ⁻¹ᵁ P.patch.c.base
    rw [← e]
    exact b.trans (j.preimage_mono a)
  let F := (d.cocycle n hc r k l hl m).onPull P g c
  have h := d.here_apply n hc r k l hl m P f j g e a b c s
  have inj : Function.Injective (j.appLE (j ''ᵁ B) B b).hom := by
    rw [← j.appIso_hom' B]
    exact (ConcreteCategory.bijective_of_isIso (j.appIso B).hom).1
  rw [← F.injective.eq_iff, map_zero, Subtype.ext_iff]
  unfold F overOpen
  rw [Hom.comp_app,ConcreteCategory.comp_apply,restrictFunctorIsoPullback_hom_app_apply,h]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ inj)

end
end RationalCurves.Cone.Data
