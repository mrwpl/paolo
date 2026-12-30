import MiyaokaMori.AlgebraicGeometry.Proj.Twist.RelativeProjEvaluationScalar
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! A closed immersion into Proj yields a lift of its generic point
to the affine cone. The homogeneous local ring embeds into the
ordinary localization. Its residue in the larger residue field
factors through the given surjective stalk map. -/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
universe u
namespace RationalCurves.EveryPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {σ A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (p : Proj 𝒜)
    {F : Type u} [Field F]

theorem lift_stalk (φ : (Proj 𝒜).presheaf.stalk p →+* F) (hs : Function.Surjective φ) :
    ∃ (E : Type u) (_ : Field E) (ρ : F →+* E) (χ : A →+* E),
      (∀ a, χ a = 0 ↔ a ∈ p.asHomogeneousIdeal) ∧
      ∀ a : 𝒜 0, χ a = ρ (φ ((Proj 𝒜).presheaf.germ ⊤ p trivial
        (Proj.zeroToGlobal 𝒜 a))) := by
  let m := p.asHomogeneousIdeal.toIdeal
  letI : m.IsPrime := p.isPrime
  let D := Localization.AtPrime m
  let E := IsLocalRing.ResidueField D
  let χ := algebraMap A m.ResidueField
  let v : HomogeneousLocalization.AtPrime 𝒜 m →+* D := algebraMap _ _
  let r := (Proj.stalkIso' 𝒜 p).toRingHom
  let ψ := (IsLocalRing.residue D).comp (v.comp r)
  have h : RingHom.ker φ ≤ RingHom.ker ψ := by
    intro s hs'
    apply RingHom.mem_ker.mpr
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    intro hu
    have h1 := (HomogeneousLocalization.isUnit_iff_isUnit_val 𝒜 m (r s)).mp hu
    have h2 : IsUnit s := by
      have e := h1.map (Proj.stalkIso' 𝒜 p).symm
      change IsUnit ((Proj.stalkIso' 𝒜 p).symm ((Proj.stalkIso' 𝒜 p) s)) at e
      rwa [RingEquiv.symm_apply_apply] at e
    have h3 := h2.map φ
    rw [RingHom.mem_ker.mp hs'] at h3
    exact not_isUnit_zero h3
  let ρ : F →+* E := φ.liftOfSurjective hs ⟨ψ,h⟩
  refine ⟨E,inferInstance,ρ,χ,fun _ => Ideal.algebraMap_residueField_eq_zero,?_⟩
  intro a
  rw [show ∀ x, ρ (φ x) = ψ x from φ.liftOfSurjective_comp_apply hs ⟨ψ,h⟩]
  change _ = IsLocalRing.residue D
    (HomogeneousLocalization.val ((Proj.stalkIso' 𝒜 p)
      ((Proj 𝒜).presheaf.germ ⊤ p trivial (Proj.zeroToGlobal 𝒜 a))))
  erw [Proj.stalkIso'_germ, Proj.zeroToGlobal_apply_val,Localization.mk_one_eq_algebraMap]
  rfl

end
end RationalCurves.EveryPoint
