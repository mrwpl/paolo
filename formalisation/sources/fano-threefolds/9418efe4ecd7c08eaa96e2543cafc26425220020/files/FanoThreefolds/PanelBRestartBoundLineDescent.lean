import StacksFrontier.AlgebraicGeometry.Variety.Geometric.GaloisInvariantClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct
import StacksFrontier.AlgebraicGeometry.Properties.ReducedClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace FanoThreefolds.PanelB.DegreeBound

/-- Descent of the actual ideal of a reduced closed subscheme from an arbitrary
Galois extension of a perfect field; support invariance already suffices. -/
theorem invariant_reduced_ideal_descends
    (k K : Type u) [Field k] [PerfectField k] [Field K] [Algebra k K] [IsGalois k K]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k))
    (J : (pullback s (Spec.map (CommRingCat.ofHom (algebraMap k K)))).IdealSheafData)
    [IsReduced J.subscheme]
    (stable : ∀ σ : K ≃ₐ[k] K, (galoisBaseChangeMap k K X s σ) ⁻¹' (J.support : Set _) =
      (J.support : Set _)) :
    ∃ I : X.IdealSheafData, IsReduced I.subscheme ∧
      I.comap (pullback.fst s (Spec.map (CommRingCat.ofHom (algebraMap k K)))) = J := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let q := pullback.fst s g
  obtain ⟨Z, hZ, hpre⟩ := exists_closed_subset_with_preimage_eq_of_galois_invariant
    k K X s J.support J.support.isClosed stable
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨Z, hZ⟩ : Closeds X)
  letI : IsReduced I.subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  let e : (I.comap q).subscheme ≅ pullback (I.subschemeι ≫ s) g :=
    I.comapIso q ≪≫ pullbackSymmetry q I.subschemeι ≪≫ pullbackRightPullbackFstIso s g I.subschemeι
  letI : IsReduced (pullback (I.subschemeι ≫ s) g) :=
    isReduced_pullback_over_perfectField _ _
  letI : IsReduced (I.comap q).subscheme := isReduced_of_isOpenImmersion e.hom
  have support : (I.comap q).support = J.support := by
    ext1
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    change q ⁻¹' ((Scheme.IdealSheafData.vanishingIdeal (⟨Z,hZ⟩ : Closeds X)).support : Set X) = _
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hpre
  exact ⟨I, inferInstance,
    (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme (I.comap q) J.support support).trans
      (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme J J.support rfl).symm⟩

end FanoThreefolds.PanelB.DegreeBound
