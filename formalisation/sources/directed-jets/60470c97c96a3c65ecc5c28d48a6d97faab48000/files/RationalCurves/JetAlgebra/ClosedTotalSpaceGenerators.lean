import RationalCurves.JetAlgebra.AffineFunctionGenerators
import MiyaokaMori.Paper.S3PositiveLine.JetNeighborhood.ConeSectionsGeneratedByFrameCoordinates

/-! Coordinate generation for any closed subscheme of a sum of a line
bundle. We reuse only the generic totalSpace.pow_sections_induction from
the pinned Apache-2.0 source, not its MMSetup-specialised cone theorem.
The closed-immersion surjectivity is Mathlib's actual sections theorem. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem closed_totalSpace_sections_induction {Y Z : Scheme.{u}} (A : Y.Modules) [A.IsLineBundle]
    (n : ℕ) (ι : Z ⟶ (Scheme.totalSpace (Scheme.Modules.pow A n)).left) [IsClosedImmersion ι]
    (U : Y.affineOpens) {a : Γ(A,U.1)} (hf : IsFrame A U.1 a)
    (P : Γ(Z, ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) → Prop)
    (hunit : ∀ r : Γ(Y,U.1), P (((ι ≫ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom).appLE U.1
      (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1)
      (by rw [Scheme.Hom.comp_preimage])).hom r))
    (hcoord : ∀ j : Fin n, P (Scheme.totalSpace.coordinateFunctionOn A n j U.1 hf.dualSec ι
      (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) le_rfl))
    (hadd : ∀ b c, P b → P c → P (b+c)) (hmul : ∀ b c, P b → P c → P (b*c)) :
    ∀ b, P b := by
  intro c
  let π := (Scheme.totalSpace (Scheme.Modules.pow A n)).hom
  let V := ι ⁻¹ᵁ π ⁻¹ᵁ U.1
  have ht : IsAffineHom π := Scheme.relativeSpec_isAffineHom _
  have hU : IsAffineOpen (π ⁻¹ᵁ U.1) := U.2.preimage π
  have hs : Function.Surjective (ι.appLE (π ⁻¹ᵁ U.1) V le_rfl).hom := by
    change Function.Surjective (ι.appLE (π ⁻¹ᵁ U.1) (ι ⁻¹ᵁ (π ⁻¹ᵁ U.1)) le_rfl).hom
    rw [Scheme.Hom.appLE_eq_app]
    exact ι.app_surjective _ hU
  obtain ⟨b, rfl⟩ := hs c
  refine Scheme.totalSpace.pow_sections_induction A n U hf
    (fun b => P ((ι.appLE (π ⁻¹ᵁ U.1) V le_rfl).hom b)) ?_ ?_ ?_ ?_ b
  · intro r
    have e := congrArg (fun φ : Γ(Y,U.1) ⟶ Γ(Z,V) => φ.hom r)
      (Scheme.Hom.appLE_comp_appLE ι π U.1 (π ⁻¹ᵁ U.1) V le_rfl le_rfl)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    rw [e]
    exact hunit r
  · intro j
    exact hcoord j
  · intro b c hb hc
    rw [map_add]
    exact hadd _ _ hb hc
  · intro b c hb hc
    rw [map_mul]
    exact hmul _ _ hb hc

theorem closed_totalSpace_adjoin {Y Z : Scheme.{u}} (A : Y.Modules) [A.IsLineBundle]
    (n : ℕ) (ι : Z ⟶ (Scheme.totalSpace (Scheme.Modules.pow A n)).left) [IsClosedImmersion ι]
    (U : Y.affineOpens) {a : Γ(A,U.1)} (hf : IsFrame A U.1 a) :
    letI : Algebra Γ(Y,U.1) Γ(Z, ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) :=
      ((ι ≫ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom).appLE U.1
        (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1)
        (by rw [Scheme.Hom.comp_preimage])).hom.toAlgebra
    Algebra.adjoin Γ(Y,U.1) (Set.range (fun j : Fin n =>
      Scheme.totalSpace.coordinateFunctionOn A n j U.1 hf.dualSec ι
        (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) le_rfl)) = ⊤ := by
  letI : Algebra Γ(Y,U.1) Γ(Z, ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) :=
      ((ι ≫ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom).appLE U.1
        (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1)
        (by rw [Scheme.Hom.comp_preimage])).hom.toAlgebra
  apply top_unique
  intro x _
  apply closed_totalSpace_sections_induction A n ι U hf
      (fun b => b ∈ Algebra.adjoin Γ(Y,U.1) (Set.range (fun j : Fin n =>
        Scheme.totalSpace.coordinateFunctionOn A n j U.1 hf.dualSec ι
          (ι ⁻¹ᵁ (Scheme.totalSpace (Scheme.Modules.pow A n)).hom ⁻¹ᵁ U.1) le_rfl)))
      (fun r => (Algebra.adjoin _ _).algebraMap_mem r)
      (fun j => Algebra.subset_adjoin ⟨j,rfl⟩)
      (fun b c hb hc => (Algebra.adjoin _ _).add_mem hb hc)
      (fun b c hb hc => (Algebra.adjoin _ _).mul_mem hb hc) x

end
end RationalCurves.JetAlgebra
