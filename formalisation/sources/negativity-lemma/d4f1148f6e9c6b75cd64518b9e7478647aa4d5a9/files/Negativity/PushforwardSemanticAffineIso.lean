import Negativity.PushforwardSemanticFiniteBirational

/-! The finite-birational normal-domain algebra lemma as an actual affine
scheme isomorphism. This is the affine chart conclusion used in Stacks 33.17.3. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Negativity

universe u

theorem finite_birational_specMap_isIso
    {R B K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [CommRing B] [CommRing K] [Algebra R B] [Algebra R K]
    [IsFractionRing R K] [Module.Finite R B]
    (j : B →ₐ[R] K) (hj : Function.Injective j) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  let φ : CommRingCat.of R ⟶ CommRingCat.of B :=
    CommRingCat.ofHom (algebraMap R B)
  haveI : IsIso φ :=
    (ConcreteCategory.isIso_iff_bijective φ).mpr
      (finite_birational_algebraMap_bijective j hj)
  change IsIso (Spec.map φ)
  infer_instance

end Negativity
