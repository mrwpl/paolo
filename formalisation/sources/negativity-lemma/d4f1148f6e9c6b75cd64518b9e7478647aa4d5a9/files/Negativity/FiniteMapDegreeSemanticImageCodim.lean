import Negativity.FiniteMapDegreeSemanticFiniteRegroup
import Negativity.FiniteMapDegreeSemanticFiberCodim

/-! A finite morphism of integral curves sends nongeneric points to
nongeneric points. This is the support condition for global degree scaling. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Order

namespace Negativity

universe u

theorem finiteMap_image_ne_genericPoint_of_affine
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B) [IsFinite f]
    (U : B.Opens) (hU : IsAffineOpen U)
    (x : f ⁻¹ᵁ U) (hx : (x : C) ≠ genericPoint C) :
    f x.1 ≠ genericPoint B := by
  intro hfy
  let V := f ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage f
  let R := Γ(B, U)
  let S := Γ(C, V)
  haveI : Nonempty U := ⟨⟨f x.1, x.2⟩⟩
  haveI : Nonempty V := ⟨x⟩
  letI : Algebra R S := (f.appLE U V le_rfl).hom.toAlgebra
  letI : Module.Finite R S :=
    (RingHom.finite_algebraMap).mp (by
      change (f.appLE U V le_rfl).hom.Finite
      rw [Scheme.Hom.appLE_eq_app]
      exact f.finite_app U hU)
  letI : Algebra.IsIntegral R S := inferInstance
  letI : IsDomain S := IsIntegral.component_integral V
  let y : U := ⟨f x.1, x.2⟩
  let p : Ideal R := (hU.primeIdealOf y).asIdeal
  let q : Ideal S := (hV.primeIdealOf x).asIdeal
  have hp : p = ⊥ := by
    change (hU.primeIdealOf y).asIdeal = ⊥
    have hg : genericPoint B ∈ U := by
      have hnon : (U : Set B).Nonempty := ⟨y.1, y.2⟩
      exact ((genericPoint_spec B).mem_open_set_iff U.isOpen).mpr (by simpa using hnon)
    have hy : y = ⟨genericPoint B, hg⟩ := Subtype.ext hfy
    rw [hy, hU.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    rfl
  have hcon : q.under R = p := by
    have he := (affineChart_under_eq_iff_fiber f U hU V hV le_rfl x y).mpr rfl
    rw [Scheme.Hom.appLE_eq_app] at he
    change (hV.primeIdealOf x).asIdeal.comap (f.appLE U V le_rfl).hom =
      (hU.primeIdealOf y).asIdeal
    rw [Scheme.Hom.appLE_eq_app]
    exact he
  have hq : q = ⊥ := q.eq_bot_of_under_eq_bot (hcon.trans hp)
  have hgenV : genericPoint C ∈ V := by
    have hnon : (V : Set C).Nonempty := ⟨x.1, x.2⟩
    exact ((genericPoint_spec C).mem_open_set_iff V.isOpen).mpr (by simpa using hnon)
  have hgen : hV.primeIdealOf x =
      hV.primeIdealOf ⟨genericPoint C, hgenV⟩ := by
    apply PrimeSpectrum.ext
    rw [hV.primeIdealOf_genericPoint, genericPoint_eq_bot_of_affine]
    exact hq
  apply hx
  have := congrArg hV.fromSpec hgen
  simpa only [hV.fromSpec_primeIdealOf] using this

theorem finiteMap_image_coheight_one
    {C B : Scheme.{u}} [IsIntegral C] [IsIntegral B]
    (f : C ⟶ B) [IsFinite f]
    (hB : Order.krullDim B = 1)
    (x : C) (hx : coheight x = 1) : coheight (f x) = 1 := by
  have hxnon : x ≠ genericPoint C := coheight_one_ne_genericPoint C x hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hmem, -⟩ :=
    B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  have hy : f x ≠ genericPoint B :=
    finiteMap_image_ne_genericPoint_of_affine f U hU ⟨x, hmem⟩ hxnon
  exact coheight_eq_one_of_ne_genericPoint B hB (f x) hy

end Negativity
