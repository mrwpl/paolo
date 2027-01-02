import RationalCurves.EveryPoint.Horizontal
import RationalCurves.ImageFieldMap
import MiyaokaMori.AlgebraicGeometry.Varieties.FunctionField.FiniteCurveField

/-! Change the coefficient field, retaining the original equations,
the marked point and a nonzero ratio minor. -/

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

theorem atGeneric_field {B X : Scheme.{u}} [IsIntegral B] {K : Type u} [Field K]
    [B.Over (Spec (CommRingCat.of K))] [X.Over (Spec (CommRingCat.of K))]
    (g : B ⟶ X) (hg : g ≫ overField K X = overField K B)
    (A : X.Opens) (ha : g (genericPoint B) ∈ A) :
    (atGeneric g A ha).comp (fieldOn K A) = Data.Chart.constantsAt K B := by
  letI : Nonempty (g ⁻¹ᵁ A) := ⟨⟨genericPoint B,ha⟩⟩
  have h := scalar_pull (U := A) hg le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  change ((B.germToFunctionField _).hom.comp (g.app A).hom).comp _ = _
  rw [RingHom.comp_assoc,h,Data.Chart.constants_on]

theorem atGeneric_dominant {B Y X : Scheme.{u}} [IsIntegral B] [IsIntegral Y]
    (ν : B ⟶ Y) [IsDominant ν] (g : Y ⟶ X) (A : X.Opens)
    (ha : g (genericPoint Y) ∈ A) (hb : (ν ≫ g) (genericPoint B) ∈ A) :
    (Scheme.dominantFunctionFieldMap ν).hom.comp (atGeneric g A ha) =
      atGeneric (ν ≫ g) A hb := by
  apply RingHom.ext
  intro a
  let U := g ⁻¹ᵁ A
  let h := (Inseparable.of_eq (Scheme.dominantMap_genericPoint ν).symm)
  change ν.stalkMap (genericPoint B) ((Y.presheaf.stalkCongr h).hom
    (Y.presheaf.germ U _ ha (g.app A a))) = _
  erw [TopCat.Presheaf.stalkCongr_hom, Y.presheaf.germ_stalkSpecializes_apply,
    ν.germ_stalkMap_apply]
  rfl

open Polynomial

theorem solution_map {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (CommRingCat.of K))] [Smooth (overField K X)]
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    [V.IsCoherent] [Mono i] {d : Data i} {n r b : ℕ}
    (A : d.Chart n r) {L F : Type u} [Field L] [Field F]
    (ρ : L →+* F) (κ : K →+* L) (α : Γ(X,A.c.base) →+* L)
    (Q : Fin (d.N+1) → Polynomial L) (h : A.ExtendedSolution κ α b Q) :
    A.ExtendedSolution (ρ.comp κ) (ρ.comp α) b (fun j => Polynomial.mapRingHom ρ (Q j)) := by
  obtain ⟨hc,hu,hd,hG,hω,j,hj⟩ := h
  have e : (Polynomial.mapRingHom ρ).comp (Polynomial.C.comp κ) =
      Polynomial.C.comp (ρ.comp κ) := by rw [← RingHom.comp_assoc,Polynomial.mapRingHom_comp_C,RingHom.comp_assoc]
  refine ⟨fun t => ?_,(map_ne_zero_iff ρ ρ.injective).mpr hu,fun t =>
    (Polynomial.natDegree_map_le).trans (hd t),fun a => ?_,fun l => ?_,j,?_⟩
  · simp only [Function.comp_apply,Polynomial.coe_mapRingHom,Polynomial.coeff_map,
      RingHom.comp_apply,hc]
  · have t := congrArg (Polynomial.mapRingHom ρ) (hG a)
    rw [MvPolynomial.map_eval₂Hom,e,map_zero] at t
    exact t
  · have h' := congrArg (Polynomial.mapRingHom ρ) (hω l)
    simp only [form,map_sum,map_mul,MvPolynomial.map_eval₂Hom,e,map_zero] at h'
    simpa only [form,Function.comp_apply,Polynomial.coe_mapRingHom,Polynomial.derivative_map]
      using h'
  · intro he
    apply hj
    apply Polynomial.map_injective ρ ρ.injective
    simpa only [Function.comp_apply,Polynomial.coe_mapRingHom,RingHom.comp_apply,
      Polynomial.map_mul,Polynomial.map_C] using he

end EveryPoint
end
end RationalCurves
