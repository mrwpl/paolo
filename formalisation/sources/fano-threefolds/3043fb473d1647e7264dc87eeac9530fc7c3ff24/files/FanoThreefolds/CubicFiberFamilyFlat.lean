import FanoThreefolds.CubicGeometry
import FanoThreefolds.CubicFiberFamilyFiber
import FanoThreefolds.CubicFiberFamilySmooth
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.LocallyPrincipalFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelB.CubicFamily
noncomputable section

variable (k : Type u) [Field k]

private theorem cartier_comap_of_iso {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (e : X ≅ Y) (f : Y ⟶ Z) (g : X ⟶ Z) (w : e.hom ≫ f = g)
    (J : Y.IdealSheafData) (hJ : I.comap f = J) (h : Stacks.Divisors.IsEffectiveCartierDivisor J) :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap g) := by
  rw [← w, I.comap_comp e.hom f, hJ]
  exact Stacks.Divisors.isPullbackDefined_of_flat e.hom J h

/-- A literal nonzero cubic cut on the standard projective space over the
residue field yields an effective Cartier divisor on the actual ambient fibre. -/
theorem residueFiber_cartier_of_nonzero_cubic
    (a : coefficientProjectiveSpace k)
    (f : ambientProjectiveSpace ((coefficientProjectiveSpace k).residueField a) ⟶
      productScheme k)
    (sq : IsPullback f (projToSpecCoeff ((coefficientProjectiveSpace k).residueField a) 4)
      (secondProjection k) ((coefficientProjectiveSpace k).fromSpecResidueField a))
    (F : polyGrading ((coefficientProjectiveSpace k).residueField a) 4 3)
    (nonzero : F.val ≠ 0)
    (eqn : (universalIdeal k).comap f = cubicIdeal _ F) :
    Stacks.Divisors.IsEffectiveCartierDivisor
      ((universalIdeal k).comap ((secondProjection k).fiberι a)) := by
  exact cartier_comap_of_iso (universalIdeal k) sq.isoPullback.symm f
    ((secondProjection k).fiberι a) sq.isoPullback_inv_fst (cubicIdeal _ F) eqn
    (FanoThreefolds.cubicEquation_cartier _ F nonzero)

/-- The quantifier includes the canonical point over the residue field of
every scheme point of the polynomial coefficient projective space. -/
abbrev HasNonzeroCubicSpecializations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K]
    (p : Spec (.of K) ⟶ coefficientProjectiveSpace k)
    (base : p ≫ coefficientStructure k = scalarStructure k K),
    ∃ F : polyGrading K 4 3, F.val ≠ 0 ∧
      (universalIdeal k).comap (ambientFiberMap k K p base) = cubicIdeal K F

/-- It is enough to check the coefficient formula on polynomial points.
The nonzero pivot supplies a nonzero polynomial. -/
theorem nonzeroCubicSpecializations_of_polynomialPoints
    (represents : ∀ (K : Type u) [Field K] [Algebra k K]
      (p : Spec (.of K) ⟶ coefficientProjectiveSpace k),
      p ≫ coefficientStructure k = scalarStructure k K →
      ∃ (F : polyGrading K 4 3) (i : CoefficientIndex) (hi : coefficientTuple K F i ≠ 0),
        p = parameterPoint k K F i hi)
    (specializes : ∀ (K : Type u) [Field K] [Algebra k K]
      (F : polyGrading K 4 3) (i : CoefficientIndex) (hi : coefficientTuple K F i ≠ 0),
      (universalIdeal k).comap (ambientFiberMap k K
        (parameterPoint k K F i hi) (parameterPoint_base F i hi)) = cubicIdeal K F) :
    HasNonzeroCubicSpecializations k := by
  intro K _ _ p base
  obtain ⟨F, i, hi, rfl⟩ := represents K p base
  refine ⟨F, ?_, specializes K F i hi⟩
  intro h
  apply hi
  simp [coefficientTuple, h]

/-- A nonzero cubic on every coefficient field point makes the entire incidence
divisor relative effective Cartier, including over nonclosed parameter points. -/
theorem universalIdeal_relativeCartier_of_specializations
    (specializes : HasNonzeroCubicSpecializations k) :
    Stacks.Divisors.IsRelativeEffectiveCartierDivisor (secondProjection k) (universalIdeal k) := by
  refine Stacks.Divisors.isRelativeEffectiveCartierDivisor_of_isLocallyPrincipal_of_fibres
    (secondProjection k) (universalIdeal k) (universalIdeal_isLocallyPrincipal k) ?_
  intro a
  let K : Type u := (coefficientProjectiveSpace k).residueField a
  let p : Spec (.of K) ⟶ coefficientProjectiveSpace k :=
    (coefficientProjectiveSpace k).fromSpecResidueField a
  let g : CommRingCat.of k ⟶ CommRingCat.of K :=
    Spec.preimage (p ≫ coefficientStructure k)
  letI : Algebra k K := g.hom.toAlgebra
  have base : p ≫ coefficientStructure k = scalarStructure k K := by
    change p ≫ coefficientStructure k = Spec.map g
    exact (Spec.map_preimage _).symm
  obtain ⟨F, nonzero, eqn⟩ := specializes K p base
  exact residueFiber_cartier_of_nonzero_cubic k a (ambientFiberMap k K p base)
    (ambientFiberMap_cartesian k K base) F nonzero eqn

theorem universalProjection_flat_of_specializations
    (specializes : HasNonzeroCubicSpecializations k) : Flat (universalProjection k) :=
  (universalIdeal_relativeCartier_of_specializations k specializes).2

end
end FanoThreefolds.PanelB.CubicFamily
