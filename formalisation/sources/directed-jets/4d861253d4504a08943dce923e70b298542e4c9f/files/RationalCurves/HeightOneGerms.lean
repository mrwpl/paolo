import RationalCurves.HeightOneDenominator
import MiyaokaMori.AlgebraicGeometry.Divisors.OrderOfVanishing.OrdZeroStalkUnit

/-! On a locally factorial integral scheme a rational function
regular at all codimension-one points of an affine open is regular there.
The stalk localization calculation adapts OrdZeroStalkUnit.lean,
MiyaokaMori 19bb10861c147ef393d002cdb03489130b653880 (Apache-2.0). -/

open CategoryTheory AlgebraicGeometry
universe u
namespace RationalCurves.Hartogs
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000

variable {X : Scheme.{u}} [IsIntegral X]
  {W : X.Opens} [Nonempty W] (a : IsAffineOpen W)

theorem in_chart (p : PrimeSpectrum Γ(X,W)) : a.fromSpec p ∈ W := by
  have hy : a.fromSpec p ∈ Set.range a.fromSpec := Set.mem_range_self p
  rwa [a.range_fromSpec] at hy

theorem denominator (p : Ideal Γ(X,W)) (hp : p.IsPrime) (g : X.functionField)
    (u : X.presheaf.stalk (a.fromSpec (⟨p,hp⟩ : PrimeSpectrum Γ(X,W))))
    (e : algebraMap _ X.functionField u = g) :
    ∃ s t : Γ(X,W), s ∉ p ∧ algebraMap Γ(X,W) X.functionField s * g =
      algebraMap Γ(X,W) X.functionField t := by
  let q : PrimeSpectrum Γ(X,W) := ⟨p,hp⟩
  let y := a.fromSpec q
  let B := X.presheaf.stalk y
  have hy : y ∈ W := in_chart a q
  letI : Algebra Γ(X,W) B := X.presheaf.algebra_section_stalk ⟨y,hy⟩
  have : IsLocalization.AtPrime B p := a.isLocalization_stalk' q hy
  have : IsScalarTower Γ(X,W) B X.functionField := functionField_isScalarTower X W ⟨y,hy⟩
  obtain ⟨⟨t,s⟩,h⟩ := IsLocalization.surj p.primeCompl (u : B)
  refine ⟨s,t,s.2,?_⟩
  have he := congrArg (algebraMap B X.functionField) h
  rw [map_mul,e,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply] at he
  exact (mul_comm _ _).trans he

variable [IsLocallyNoetherian X] (fac : ∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x))

include a in
theorem all_denominators (g : X.functionField)
    (h : ∀ y ∈ W, Order.coheight y = 1 →
      ∃ u : X.presheaf.stalk y, algebraMap _ X.functionField u = g) :
    ∀ p : Ideal Γ(X,W), p.IsPrime → p.height = 1 →
      ∃ s t : Γ(X,W), s ∉ p ∧ algebraMap Γ(X,W) X.functionField s * g =
        algebraMap Γ(X,W) X.functionField t := by
  intro p hp h1
  let z : PrimeSpectrum Γ(X,W) := ⟨p,hp⟩
  have hz : Order.coheight (a.fromSpec z) = 1 := by
    have e₁ := coheight_eq_of_isOpenImmersion a.fromSpec (x := z)
    have e₂ := idealHeight_eq_coheight Γ(X,W) z
    exact e₁.trans (e₂.symm.trans h1)
  obtain ⟨v,hv⟩ := h _ (in_chart a z) hz
  exact denominator a p hp g v hv

include a fac in
theorem regular_germ (g : X.functionField)
    (h : ∀ y ∈ W, Order.coheight y = 1 →
      ∃ u : X.presheaf.stalk y, algebraMap _ X.functionField u = g) (y : X) (hy : y ∈ W) :
    ∃ u : X.presheaf.stalk y, algebraMap (X.presheaf.stalk y) X.functionField u = g := by
  have : IsFractionRing Γ(X,W) X.functionField := functionField_isFractionRing_of_isAffineOpen X W a
  let : Algebra Γ(X,W) (X.presheaf.stalk y) := X.presheaf.algebra_section_stalk ⟨y,hy⟩
  have : IsScalarTower Γ(X,W) (X.presheaf.stalk y) X.functionField := functionField_isScalarTower X W ⟨y,hy⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (a.primeIdealOf ⟨y,hy⟩).asIdeal :=
    a.isLocalization_stalk ⟨y,hy⟩
  have : UniqueFactorizationMonoid (X.presheaf.stalk y) := fac y
  exact regular_fraction (a.primeIdealOf ⟨y,hy⟩).asIdeal (X.presheaf.stalk y) g
    (all_denominators a g h)

include a fac in
theorem at_stalk (g : X.functionField)
    (h : ∀ y ∈ W, Order.coheight y = 1 →
      ∃ u : X.presheaf.stalk y, algebraMap _ X.functionField u = g) (m : Ideal Γ(X,W)) (hm : m.IsPrime) :
    ∃ s t : Γ(X,W), s ∉ m ∧ algebraMap Γ(X,W) X.functionField s * g =
      algebraMap Γ(X,W) X.functionField t := by
  obtain ⟨u,e⟩ := regular_germ a fac g h _ (in_chart a ⟨m,hm⟩)
  exact denominator a m hm g u e

include a fac in
theorem chart (g : X.functionField)
    (h : ∀ y ∈ W, Order.coheight y = 1 →
      ∃ u : X.presheaf.stalk y, algebraMap _ X.functionField u = g) :
    ∃ s : Γ(X,W), X.germToFunctionField W s = g :=
  global (A := Γ(X,W)) g (at_stalk a fac g h)

end
end RationalCurves.Hartogs
