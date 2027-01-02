import Mathlib.RingTheory.Kaehler.Basic

/-! A tangent vector with values in the image field evaluates
relative differentials semilinearly. -/
namespace RationalCurves.Extension
noncomputable section

variable {B K F : Type*} [CommRing B]
  [Field K] [Field F] [Algebra K F]

theorem relative_forms (R : Type*) [CommRing R] [Algebra R B]
    (g : B →+* F) (D : Derivation K F F)
    (h : ∀ r : R, D (g (algebraMap R B r)) = 0) :
    ∃ z : Ω[B⁄R] →ₛₗ[g] F, ∀ b, z (KaehlerDifferential.D R B b) = D (g b) := by
  letI := g.toAlgebra
  letI := (g.comp (algebraMap R B)).toAlgebra
  haveI : IsScalarTower R B F := IsScalarTower.of_algebraMap_eq' rfl
  let z : B →ₗ[R] F := {
    toFun := fun b => D (g b)
    map_add' := fun x y => by rw [map_add, map_add]
    map_smul' := fun r x => by
      rw [Algebra.smul_def,map_mul,D.leibniz,h,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def]
      rfl }
  let d := Derivation.mk' z (fun x y => by
    change D (g (x*y)) = g x * D (g y) + g y * D (g x)
    rw [map_mul,D.leibniz,smul_eq_mul,smul_eq_mul])
  refine ⟨{ toFun := d.liftKaehlerDifferential
            map_add' := map_add _
            map_smul' := fun c v => d.liftKaehlerDifferential.map_smul c v },?_⟩
  exact fun b => Derivation.liftKaehlerDifferential_comp_D d b

end
end RationalCurves.Extension
