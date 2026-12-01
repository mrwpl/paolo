import Negativity.GenericCenterSupportCurve
import Negativity.NegativityReductionSupportCriterion
import Negativity.NegativityReductionBaseNonunit
import Negativity.NegativityReductionPrincipalExponentPositive
import Negativity.NegativityReductionBoundaryUnitLocus
import Negativity.SurfaceExceptionalHorizontalIncidence
import Negativity.BirationalConnectedFibersStacks
import Negativity.TargetStatement

/-!
The arbitrary-dimensional crossing criterion and the approved Negativity
Lemma statement. The fiber curve is selected over the actual residue field
of the possibly nonclosed center; no field extension or Bertini argument is
used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem hasAffinePrincipalBoundarySupportCrossing_of_birational_normal
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D)) :
    HasAffinePrincipalBoundarySupportCrossing
      (normalVariety_isNoetherian sY) f hf D n P := by
  letI : IsNoetherian Y := normalVariety_isNoetherian sY
  let hnormalY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) :=
    IsNormalVariety.integrallyClosed_stalk sY
  let hnormalX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x) :=
    IsNormalVariety.integrallyClosed_stalk sX
  intro U hU hU0 g hg a b hb y hyU hyneg hyexc
  dsimp only
  letI : Nonempty U := hU0
  let h : Y.functionField := birationalMorphism_functionFieldEquiv f hf
    (X.germToFunctionField U g)
  have hh : h ≠ 0 := birational_baseSection_rational_ne_zero f hf U g hg
  let Q : CartierPresentation
      ((b • (n • D)) + principalQWeilDivisor Y (h ^ a)) :=
    (P.nsmul b).addPrincipal (h ^ a) (pow_ne_zero a hh)
  intro heff hyzero
  have hyco : coheight y = 1 := negative_coefficient_coheight_one D y hyneg
  have ha : 0 < a :=
    principal_exponent_pos_of_negative_boundary D n b a hn hb h hh y hyneg hyzero
  have hgv : ¬ IsUnit (X.presheaf.germ U (f.base y) hyU g) :=
    baseSection_germ_nonunit_of_negative_principal_boundary
      f hf D n hn U g hg a b hb y hyU hyneg hyzero
  have hSupp : ∃ z : Y, f.base z = f.base y ∧ z ∈ Q.effectiveSupport :=
    adjusted_support_meets_fiber_of_base_nonunit
      hnormalY hnormalX f hf D hpush n b a hn hb ha
      U hU (f.base y) hyU g hg hgv Q heff
  have hAvoid : ∃ w : Y, f.base w = f.base y ∧ w ∉ Q.effectiveSupport := by
    obtain ⟨V, hyV, hunitV⟩ :=
      Q.exists_open_unit_locus_of_zero_coefficient hnormalY y hyco hyzero
    exact ⟨y, rfl, fun hs => hs.2 (hunitV y hyV)⟩
  letI : PreconnectedSpace (f.fiber (f.base y)) :=
    birational_preconnected_fibers hnormalX f hf (f.base y)
  exact Q.exists_contractedCurve_crossing_effectiveSupport
    hnormalY f U heff (f.base y) hyU hSupp hAvoid

theorem negativityLemmaStatement_proved : NegativityLemmaStatement := by
  intro k _ Y X sY sX _ _ f hf_over _ hf D hD hnef hpush
  obtain ⟨n, hn, ⟨P⟩⟩ := hD
  exact effective_of_affine_principal_boundary_support_crossing
    sY sX f hf D ⟨n, hn, ⟨P⟩⟩ hnef hpush n hn P
    (hasAffinePrincipalBoundarySupportCrossing_of_birational_normal
      sY sX f hf D hpush n hn P)

end Negativity
