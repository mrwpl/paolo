import FanoThreefolds.PanelEResidualProductGeometry
import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
import MMP.AlgebraicGeometry.Resolution.DivisorialPart
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeUnits
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Product

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE

attribute [local instance] recognitionDivisorInvertible
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Isomorphic invertible sheaves give the same complete ideal, including
the infinitesimal structure of its zero scheme. -/
theorem productDatum_baseIdeal_congr {X : Scheme.{u}} {L M : X.Modules}
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M] (e : L ≅ M) :
    fixedCompleteBaseIdeal L = fixedCompleteBaseIdeal M := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    exact (Stacks.Divisors.zeroScheme_congr_iso e a).symm.le.trans
      (le_iSup (zeroScheme X M) (e.hom.app ⊤ a))
  · refine iSup_le fun b => ?_
    exact (Stacks.Divisors.zeroScheme_congr_iso e.symm b).symm.le.trans
      (le_iSup (zeroScheme X L) (e.inv.app ⊤ b))

/-- Scheme-theoretic containment in the d-th power of the ideal of a centre
implies order at least d at each of its points. -/
theorem productDatum_order_at_support {V : Scheme.{u}} (I Q : V.IdealSheafData)
    (d : ℕ) (below : I ≤ Q ^ d) (z : V) (inside : z ∈ Q.support) :
    (d : ℕ∞) ≤ MMP.Resolution.multAt I z := by
  unfold MMP.Resolution.multAt
  apply (MMP.Resolution.natCast_le_idealOrder_iff' _ d).2
  have w := AlgebraicGeometry.IdealSheafData.stalk_mono below z
  rw [AlgebraicGeometry.IdealSheafData.stalk_pow] at w
  apply w.trans
  apply Ideal.pow_right_mono _ d
  exact le_maximalIdeal fun top =>
    ((AlgebraicGeometry.IdealSheafData.stalk_eq_top_iff_not_mem_support Q z).mp top) inside

theorem productDatum_smoothVariety {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k s] [Smooth s] :
    AlgebraicGeometry.IsSmoothVariety k (pullback.fst s (projToSpecCoeff k 1) ≫ s) := by
  let p := projToSpecCoeff k 1
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral (Proj (polyGrading k 1)) := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : AlgebraicGeometry.IsVariety k p := {}
  letI : AlgebraicGeometry.IsVariety k (pullback.fst s p ≫ s) := AlgebraicGeometry.isVariety_pullback k s p
  letI : SmoothOfRelativeDimension 1 p := Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff k 1
  letI : Smooth p := SmoothOfRelativeDimension.smooth 1 p
  exact (AlgebraicGeometry.isSmoothVariety_iff_smooth k (pullback.fst s p ≫ s)).2 inferInstance

/-- A Cartier representative on the actual product and equality of its
complete base ideal with pullback of the original complete base ideal. -/
theorem productDatum_exists_divisor {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k s] [Smooth s]
    (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A] :
    let p := projToSpecCoeff k 1
    let f := pullback.fst s p
    let P := pullback s p
    letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
    letI : IsLocallyNoetherian P :=
      @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
        (isLocallyNoetherian_Spec.mpr inferInstance)
    letI : CompactSpace P := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
      productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
    letI : IsNormal P := @isNormal_of_smooth_over_field k _ P (f ≫ s)
      productSmooth.toSmooth
    ∃ (D : MMP.Mori.Divisor P) (cart : D.IsCartier),
      letI := cart.isInvertibleModule_divisorialSheaf
      Nonempty (D.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj A) ∧
        fixedCompleteBaseIdeal D.divisorialSheaf = (fixedCompleteBaseIdeal A).comap f := by
  dsimp only
  let p := projToSpecCoeff k 1
  let f := pullback.fst s p
  let P : Scheme.{u} := pullback s p
  letI productSmooth : AlgebraicGeometry.IsSmoothVariety k (f ≫ s) := productDatum_smoothVariety s
  letI : IsLocallyNoetherian P :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ (f ≫ s) productSmooth.toLocallyOfFiniteType
      (isLocallyNoetherian_Spec.mpr inferInstance)
  letI : CompactSpace P := @QuasiCompact.compactSpace_of_compactSpace _ _ (f ≫ s)
    productSmooth.toQuasiCompact PrimeSpectrum.compactSpace
  letI : IsNormal P := @isNormal_of_smooth_over_field k _ P (f ≫ s) productSmooth.toSmooth
  letI := isInvertible_pullbackObj f A
  have dictionary := MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k (f ≫ s)
  obtain ⟨D,⟨e⟩⟩ := dictionary.2.2.2.2.1 ((Scheme.Modules.pullback f).obj A) inferInstance
  have cart := dictionary.1 D
  letI := cart.isInvertibleModule_divisorialSheaf
  exact ⟨D,cart,⟨e⟩,(productDatum_baseIdeal_congr e).trans (residualProduct_completeBaseIdeal s A)⟩

/-- The doubled point controls every point of its product fibre, for any
Cartier representative of the pulled-back line. -/
theorem productDatum_multiplicity {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (A : X.Modules) [Stacks.Ample.IsInvertibleModule X A]
    (x : X) (closed : IsClosed ({x} : Set X))
    (twice : ∀ a : Γ(A,⊤), AlgebraicGeometry.IdealSheafData.stalk (zeroScheme X A a) x ≤
      maximalIdeal (X.presheaf.stalk x) ^ 2) :
    let p := projToSpecCoeff k 1
    let f := pullback.fst s p
    let Q := (Scheme.IdealSheafData.vanishingIdeal (⟨{x},closed⟩ : Closeds X)).comap f
    ∀ (L : (pullback s p).Modules) [Stacks.Ample.IsInvertibleModule (pullback s p) L]
      (e : L ≅ (Scheme.Modules.pullback f).obj A) (z : (pullback s p : Scheme.{u}).carrier), z ∈ Q.support →
        (2 : ℕ∞) ≤ MMP.Resolution.multAt (fixedCompleteBaseIdeal L) z := by
  intro p f Q L _ e z hz
  letI := isInvertible_pullbackObj f A
  have below : fixedCompleteBaseIdeal L ≤ Q ^ 2 :=
    (productDatum_baseIdeal_congr e).le.trans (residualProduct_double_point s A x closed twice)
  exact productDatum_order_at_support (fixedCompleteBaseIdeal L) Q 2 below z hz

end FanoThreefolds.PanelE
