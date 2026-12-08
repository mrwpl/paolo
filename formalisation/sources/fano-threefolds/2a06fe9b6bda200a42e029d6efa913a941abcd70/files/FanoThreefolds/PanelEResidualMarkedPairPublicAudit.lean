import FanoThreefolds

open AlgebraicGeometry CategoryTheory TopologicalSpace
open FanoThreefolds FanoThreefolds.PanelE
open Stacks.HomogeneousIdeal
open FanoThreefolds.PanelE.PointProjAtlas (equationsIdeal quotientInclusion)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u v w

namespace FanoThreefolds.PanelE.Audit.MarkedPair

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

#check @pointBase_transport_polarization
#check @PointProjAtlas.geometry_of_original_equation_model
#check @anticanonicalFailure_polarized_marked_witness
#check @threshold_first_blowup_codim_three
#check @resolved_system_lc_average

private noncomputable abbrev sectionsIdeal {X : Scheme.{u}} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L] : X.IdealSheafData :=
  ⨆ t : Γ(L, ⊤), zeroScheme X L t

example {X Y : Scheme.{u}} (e : X ≅ Y) (M : Y.Modules) (N : X.Modules)
    [Stacks.Ample.IsInvertibleModule Y M] [Stacks.Ample.IsInvertibleModule X N]
    (polarized : (Scheme.Modules.pullback e.hom).obj M ≅ N) :
    sectionsIdeal N = (sectionsIdeal M).comap e.hom ∧
      topologicalKrullDim (sectionsIdeal N).subscheme = topologicalKrullDim (sectionsIdeal M).subscheme ∧
      ∀ (x : X) (m : ℕ), AlgebraicGeometry.IdealSheafData.stalk (sectionsIdeal N) x ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ m ↔
        AlgebraicGeometry.IdealSheafData.stalk (sectionsIdeal M) (e.hom x) ≤
          IsLocalRing.maximalIdeal (Y.presheaf.stalk (e.hom x)) ^ m :=
  pointBase_transport_polarization e M N polarized

example {E : Type u} [Field E] [IsAlgClosed E] (K : Type v) [Field K] [Algebra E K]
    (T : Type w) [Field T] [Algebra E T]
    {n l : ℕ} (deg : Fin l → ℕ) (F : ∀ j, polyGrading E n (deg j))
    {X : Scheme.{v}} [IsIntegral X] (p : X ⟶ Spec (.of K)) [Smooth p]
    (dimension : topologicalKrullDim X = 3) :
    let A : ∀ j, polyGrading K n (deg j) := fun j =>
      ⟨MvPolynomial.map (algebraMap E K) (F j).val, (F j).property.map _⟩
    let B : ∀ j, polyGrading T n (deg j) := fun j =>
      ⟨MvPolynomial.map (algebraMap E T) (F j).val, (F j).property.map _⟩
    let I := equationsIdeal deg F
    let J := equationsIdeal deg A
    let B' := equationsIdeal deg B
    ∀ e : X ≅ AlgebraicGeometry.Proj (quotientGrading J),
      e.hom ≫ (quotientInclusion J ≫ projToSpecCoeff K n) = p →
        (IsProjectiveVariety E (quotientInclusion I ≫ projToSpecCoeff E n) ∧
          Smooth (quotientInclusion I ≫ projToSpecCoeff E n) ∧
          topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading I)) = 3) ∧
        (IsProjectiveVariety T (quotientInclusion B' ≫ projToSpecCoeff T n) ∧
          Smooth (quotientInclusion B' ≫ projToSpecCoeff T n) ∧
          topologicalKrullDim (AlgebraicGeometry.Proj (quotientGrading B')) = 3) :=
  by
    intro A B I J BT e triangle
    exact PointProjAtlas.geometry_of_original_equation_model deg F K T p dimension e triangle

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProjectiveVariety k p] [Smooth p] (hd : topologicalKrullDim X = 3) :
    let L := sheafDual (Scheme.Hom.relativeDifferentialForms p 3)
    letI line := PanelG.threefoldAnticanonicalInvertible p hd
    let c := X.picardClass L ((Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).2 line)
    Scheme.Modules.IsAmple X L → MMP.Mori.picardNumber p = 1 →
      IsGreatest {r : ℤ | 0 < r ∧ ∃ M : X.picardGroup, c = r • M} 1 →
      ¬ Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(L, ⊤) → Γ(L, ⊤)) →
      topologicalKrullDim (sectionsIdeal L).subscheme ≤ 1 ∧
        ∃ (a : Γ(L, ⊤)) (_ : a ≠ 0) (x : X) (_ : IsClosed ({x} : Set X)),
          AlgebraicGeometry.IdealSheafData.stalk (sectionsIdeal L) x ≤
            IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 ∧
          ∃ (m : ℕ) (_ : 0 < m) (N : ℕ) (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k N)),
            IsClosedImmersion j ∧ j ≫ projToSpecCoeff k N = p ∧
              Nonempty (Stacks.Ample.tensorPowModule X L (m : ℤ) ≅ smallAmpleHyperplane j) :=
  anticanonicalFailure_polarized_marked_witness p hd

open MMP.Mori

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (p : X ⟶ Spec (.of k)) (variety : AlgebraicGeometry.IsVariety k p)
    [Smooth p] {n : ℕ} {K : Divisor X} (canonical : K.IsCanonicalDivisor p n)
    (Z : IrreducibleCloseds X) (height : codimension Z = 3)
    (regular : MMP.Resolution.IsSmoothBlowup p
      (Scheme.IdealSheafData.vanishingIdeal (⟨(Z : Set X), Z.isClosed⟩ : Closeds X))) :
    ∃ v : DivisorOver k p, v.IsExceptional ∧ v.f v.E.genericPoint = Z.isIrreducible.genericPoint ∧
      IsDiscrepancy p n K (0 : QDivisor X) v (2 : ℚ) :=
  threshold_first_blowup_codim_three p variety canonical Z height regular

example {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [QuasiCompact p] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {f : Y ⟶ X}
    {n m l : ℕ} {K D : Divisor X} {a : ℚ} {E : Fin l → MMP.Mori.PrimeDivisor Y}
    {discr coef : Fin l → ℚ} {mult : Fin l → ℕ} (dimension : 2 ≤ n)
    (adapted : IsBasepointFreeAdaptedResolution p n K 0 D a m f E discr coef mult)
    (base : ¬ (m • D).IsBasepointFree) :
    ∃ (q : ℚ) (a b : (m • D).divisorialSubmodule ⊤) (ha : a ≠ 0) (hb : b ≠ 0),
      let B := (min q 2 / 2) • Divisor.toQDivisor ((m • D).zeroDivisor a ha + (m • D).zeroDivisor b hb)
      0 < q ∧ IsLcPair p n K B ∧
        (q ≤ 2 → ∃ v : DivisorOver k p, IsDiscrepancy p n K B v (-1) ∧
          (v.center : Set X) ⊆ ((m • D).baseLocus : Set X)) :=
  resolved_system_lc_average dimension adapted base

end FanoThreefolds.PanelE.Audit.MarkedPair

#print axioms FanoThreefolds.PanelE.PointProjAtlas.integral_of_smooth_presentedIso
#print axioms FanoThreefolds.PanelE.PointProjAtlas.integral_coefficientExtension_of_isAlgClosed
#print axioms FanoThreefolds.PanelE.PointProjAtlas.geometry_of_original_equation_model
#print axioms FanoThreefolds.PanelE.PointProjAtlas.actualThreeForms_restrict_d
#print axioms FanoThreefolds.PanelE.pointBase_fixedIdeal_of_iso
#print axioms FanoThreefolds.PanelE.pointBase_transport_polarization
#print axioms FanoThreefolds.PanelE.anticanonicalFailure_polarized_marked_witness
#print axioms FanoThreefolds.PanelE.residualMixed_denominator
#print axioms FanoThreefolds.PanelE.residualMixed_weil_equalities
#print axioms FanoThreefolds.PanelE.residualMixed_members_class
#print axioms FanoThreefolds.PanelE.productDatum_smoothVariety
#print axioms FanoThreefolds.PanelE.productDatum_exists_divisor
#print axioms FanoThreefolds.PanelE.productDatum_multiplicity
#print axioms FanoThreefolds.PanelE.threshold_lc_of_resolved_crepant
#print axioms FanoThreefolds.PanelE.threshold_first_blowup_codim_three
#print axioms FanoThreefolds.PanelE.resolved_system_lc_average
#print axioms FanoThreefolds.PanelE.resolved_system_two_original_snc_members
#print axioms FanoThreefolds.PanelE.exists_nonzero_of_complete_base_dimension_lt
