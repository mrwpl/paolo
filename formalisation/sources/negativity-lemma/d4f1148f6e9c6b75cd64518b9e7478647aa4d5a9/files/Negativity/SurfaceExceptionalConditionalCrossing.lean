import Negativity.SurfaceExceptionalHorizontalIncidence
import Negativity.SurfaceExceptionalCurveSupportCrossing
import Negativity.NegativityReductionBaseNonunit
import Negativity.NegativityReductionPrincipalExponentPositive
import Negativity.NegativityReductionBoundaryUnitLocus
import Negativity.NegativityReductionSupportCriterion

/-! The complete surface crossing criterion, conditional on connectedness
of every actual proper birational fiber. This is an intermediate theorem:
the approved target has no connected-fiber hypothesis. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order Set TopologicalSpace

namespace Negativity

universe u

theorem hasAffinePrincipalBoundarySupportCrossing_of_preconnected_closed_surface_fibers
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (hconn : ∀ x : X, IsClosed ({x} : Set X) → PreconnectedSpace (f.fiber x)) :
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
  have hxclosed : IsClosed ({f.base y} : Set X) :=
    exceptional_prime_image_isClosed_of_dim_two hX f hf y hyco hyexc
  have hxng : f.base y ≠ genericPoint X := by
    intro hgxy
    have hygen := birational_preimage_genericPoint_eq_genericPoint f hf y hgxy
    have hzero : coheight y = 0 := by
      rw [hygen]
      exact coheight_top Y
    exact one_ne_zero (hyco.symm.trans hzero)
  have hSupp : ∃ z : Y, f.base z = f.base y ∧ z ∈ Q.effectiveSupport :=
    adjusted_support_meets_fiber_of_base_nonunit
      hnormalY hnormalX f hf D hpush n b a hn hb ha
      U hU (f.base y) hyU g hg hgv Q heff
  have hAvoid : ∃ w : Y, f.base w = f.base y ∧ w ∉ Q.effectiveSupport := by
    obtain ⟨V, hyV, hunitV⟩ :=
      Q.exists_open_unit_locus_of_zero_coefficient hnormalY y hyco hyzero
    exact ⟨y, rfl, fun hs => hs.2 (hunitV y hyV)⟩
  letI : PreconnectedSpace (f.fiber (f.base y)) := hconn (f.base y) hxclosed
  exact Q.exists_contractedCurve_support_crossing_of_connected_fiber
    sY hnormalY hnormalX hX hY f hf U heff
    (f.base y) hyU hxclosed hxng hyexc hSupp hAvoid

/-- The earlier all-fibers version, retained with its exact declaration. -/
theorem hasAffinePrincipalBoundarySupportCrossing_of_preconnected_surface_fibers
    {k : Type u} [Field k]
    {Y X : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    [IsNormalVariety sY] [IsNormalVariety sX]
    (hX : krullDim X = 2) (hY : krullDim Y = 2)
    (f : Y ⟶ X) [IsProper f] (hf : IsBirationalMorphism f)
    (D : QWeilDivisor Y)
    (hpush : EffectiveCycle (pushforwardCycle f D))
    (n : ℕ) (hn : 0 < n) (P : CartierPresentation (n • D))
    (hconn : ∀ x : X, PreconnectedSpace (f.fiber x)) :
    HasAffinePrincipalBoundarySupportCrossing
      (normalVariety_isNoetherian sY) f hf D n P :=
  hasAffinePrincipalBoundarySupportCrossing_of_preconnected_closed_surface_fibers
    sY sX hX hY f hf D hpush n hn P (fun x _ => hconn x)

end Negativity
