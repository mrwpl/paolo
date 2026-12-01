import Negativity.DegreeSemanticAssociatedFiber
import Negativity.FiniteMapDegreeSemanticGlobalRegroup

/-! Finite birational invariance of the actual signed associated-Cartier
sheaf rational-section degree on singular proper integral curves. This is
the local-length route to Stacks 33.44.4, without coherent cohomology. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

namespace Negativity

universe u

theorem CartierPresentation.associatedDegree_normalization_eq
    {k : Type u} [Field k]
    {C Y : Scheme.{u}} [IsIntegral C]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    {D : QWeilDivisor Y} (P : CartierPresentation D)
    (i : C ⟶ Y) (sC : C ⟶ Spec (.of k)) [IsProper sC]
    (hC : Order.krullDim C = 1)
    (y₀ : Y)
    (h₀C : i.base (genericPoint C) ∈ P.chart y₀) :
    letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
    let Nscheme := normalizeScheme C
    letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
    letI : IsNoetherian Nscheme :=
      normalizeScheme_isNoetherian_of_proper_curve k C sC hC
    letI : IsNoetherian C := noetherian_of_proper_over_field C sC
    letI : IsProper (normalizeMap C ≫ sC) :=
      normalizeStructure_isProper_of_proper_curve k C sC hC
    let f := normalizeMap C
    letI : Surjective f := normalizeMap_surjective C
    letI : IsDominant f := inferInstance
    let hmap : f (genericPoint Nscheme) = genericPoint C :=
      dominant_map_genericPoint f
    let h₀N : (f ≫ i).base (genericPoint Nscheme) ∈ P.chart y₀ := by
      simpa [Scheme.Hom.comp_apply, hmap] using h₀C
    P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sC) y₀ h₀N =
      P.associatedRationalSectionDegreeFrom i sC y₀ h₀C := by
  classical
  letI : QuasiSeparatedSpace C := quasiSeparatedSpace_of_quasiSeparated sC
  letI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian sC
  let Nscheme := normalizeScheme C
  letI : IsIntegral Nscheme := normalizeScheme_isIntegral C
  letI : IsNoetherian Nscheme :=
    normalizeScheme_isNoetherian_of_proper_curve k C sC hC
  letI : IsNoetherian C := noetherian_of_proper_over_field C sC
  let f := normalizeMap C
  letI : IsFinite f := normalizeMap_isFinite_of_proper_curve k C sC hC
  letI : IsProper (f ≫ sC) :=
    normalizeStructure_isProper_of_proper_curve k C sC hC
  letI : Surjective f := normalizeMap_surjective C
  haveI : IsDominant f := inferInstance
  let hmap : f (genericPoint Nscheme) = genericPoint C :=
    dominant_map_genericPoint f
  let h₀N : (f ≫ i).base (genericPoint Nscheme) ∈ P.chart y₀ := by
    simpa [Scheme.Hom.comp_apply, hmap] using h₀C
  let w : Nscheme → ℚ := fun y =>
    (P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀N y : ℚ) *
      ((f ≫ sC).residueDegree y : ℚ)
  let v : C → ℚ := fun x =>
    (P.associatedRationalSectionOrderFrom i y₀ h₀C x : ℚ) *
      (sC.residueDegree x : ℚ)
  letI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace sC
  letI : CompactSpace Nscheme :=
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sC)
  have hw : (Function.support w).Finite := by
    apply ((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀N :
      QWeilDivisor Nscheme) : AlgebraicCycle Nscheme ℚ).finite_support.subset
    intro y hy
    change (P.associatedRationalSectionOrderFrom (f ≫ i) y₀ h₀N y : ℚ) *
      ((f ≫ sC).residueDegree y : ℚ) ≠ 0 at hy
    change (((P.associatedRationalSectionDivisorFrom (f ≫ i) y₀ h₀N :
      QWeilDivisor Nscheme) : AlgebraicCycle Nscheme ℚ) y) ≠ 0
    rw [P.associatedRationalSectionDivisorFrom_apply]
    intro hz
    exact hy (by simp [hz])
  have hv : (Function.support v).Finite := by
    apply ((P.associatedRationalSectionDivisorFrom i y₀ h₀C :
      QWeilDivisor C) : AlgebraicCycle C ℚ).finite_support.subset
    intro x hx
    change (P.associatedRationalSectionOrderFrom i y₀ h₀C x : ℚ) *
      (sC.residueDegree x : ℚ) ≠ 0 at hx
    change (((P.associatedRationalSectionDivisorFrom i y₀ h₀C :
      QWeilDivisor C) : AlgebraicCycle C ℚ) x) ≠ 0
    rw [P.associatedRationalSectionDivisorFrom_apply]
    intro hz
    exact hx (by simp [hz])
  have hfin (x : C) : (f ⁻¹' {x}).Finite := f.finite_preimage_singleton x
  have hfib (x : C) :
      letI : Fintype {y : Nscheme // f y = x} := (hfin x).fintype
      ∑ y : {y : Nscheme // f y = x}, w y.1 = v x := by
    have hpoint := P.associatedOrder_normalization_globalFiber i sC hC y₀ h₀C x
    dsimp only at hpoint ⊢
    exact hpoint
  have hsum := finsum_scalar_of_finite_fiber_scalar f w v 1 hw hv hfin
    (fun x => by simpa only [one_mul] using hfib x)
  simp only [one_mul] at hsum
  change P.associatedRationalSectionDegreeFrom (f ≫ i) (f ≫ sC) y₀ h₀N =
    P.associatedRationalSectionDegreeFrom i sC y₀ h₀C
  simpa [CartierPresentation.associatedRationalSectionDegreeFrom,
    curveWeilDegree, AlgebraicCycle.degree_apply,
    P.associatedRationalSectionDivisorFrom_apply, w, v,
    nsmul_eq_mul, mul_comm] using hsum

end Negativity
