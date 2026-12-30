import RationalCurves.EveryPoint.ComponentImage
import RationalCurves.EveryPoint.OmegaTest
import RationalCurves.ExtendFieldDerivation

/-! Descend from a component to its own reduced image. Only the two
curve fields enter the separability calculation. -/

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
open Data.Chart
variable {K : Type u} [Field K] {X S : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
    [S.Over (Spec (CommRingCat.of K))]
    {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
    (D : IntegralCurve K S) (Z : IntegralCurve K X)

theorem extend_image [CharZero K]
    (π : D.carrier ⟶ Z.carrier) [IsDominant π]
    (hπ : π ≫ overField K Z.carrier = overField K D.carrier) :
    letI := (constantsAt K D.carrier).toAlgebra
    letI := (constantsAt K Z.carrier).toAlgebra
    ∀ d : Derivation K Z.carrier.functionField Z.carrier.functionField,
      ∃ δ : Derivation K D.carrier.functionField D.carrier.functionField,
      ∀ a, δ (Scheme.dominantFunctionFieldMap π a) = Scheme.dominantFunctionFieldMap π (d a) := by
  letI := (constantsAt K D.carrier).toAlgebra
  letI := (constantsAt K Z.carrier).toAlgebra
  letI := (Scheme.dominantFunctionFieldMap π).hom.toAlgebra
  have : IsScalarTower K Z.carrier.functionField D.carrier.functionField :=
    IsScalarTower.of_algebraMap_eq' (base_constants π hπ).symm
  have : IsProper (overField K Z.carrier) := Z.isProper
  have : IsProper (overField K D.carrier) := D.isProper
  have h₁ : Algebra.trdeg K Z.carrier.functionField = 1 :=
    field_trdeg (K := K) Z.carrier Z.dim_eq_one
  have h₂ : Algebra.trdeg K D.carrier.functionField = 1 :=
    field_trdeg (K := K) D.carrier D.dim_eq_one
  have : Algebra.IsAlgebraic Z.carrier.functionField D.carrier.functionField := by
    apply trdeg_eq_zero_iff.mp
    by_contra h
    have t := add_le_add (le_refl (Algebra.trdeg K Z.carrier.functionField))
      (Cardinal.one_le_iff_ne_zero.mpr h)
    rw [trdeg_add_eq,h₁,h₂,one_add_one_eq_two] at t
    exact (by norm_num : ¬ (2 : Cardinal.{u}) ≤ 1) t
  have : CharZero Z.carrier.functionField :=
    charZero_of_injective_algebraMap (algebraMap K Z.carrier.functionField).injective
  intro d
  exact Extension.lift_derivation d

theorem kills_down {F L : Type u} [Field F] [Field L] [Algebra K F] [Algebra K L]
    (l : F →+* L) {U : X.Opens} (a : Γ(X,U) →+* F)
    (d : Derivation K F F) (δ : Derivation K L L)
    (he : ∀ b, δ (l b) = l (d b)) (h : Kills i (l.comp a) δ) : Kills i a d := by
  intro z hz w hw
  let t : Γ(Omega (overField K X),U) →ₛₗ[l.comp a] L :=
    { toFun := fun v => l (z v)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c v => by rw [map_smulₛₗ,smul_eq_mul,map_mul]; rfl }
  have ht : Eval _ δ t := by
    intro x
    exact (congrArg l (hz x)).trans (he _).symm
  exact l.injective ((h t ht w hw).trans l.map_zero.symm)

end EveryPoint
end
end RationalCurves
