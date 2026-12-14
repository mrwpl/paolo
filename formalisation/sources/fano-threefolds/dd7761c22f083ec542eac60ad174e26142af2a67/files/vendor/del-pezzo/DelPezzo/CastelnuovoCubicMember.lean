import DelPezzo.CastelnuovoAnticanonicalMembers
import StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.PlaneConic
import StacksFrontier.AlgebraicGeometry.Curves.LargeDegreeVanishing
import StacksFrontier.AlgebraicGeometry.Curves.Models.PlaneCurveModel
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.VeryAmpleLargeDegree
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase
import StacksFrontier.AlgebraicGeometry.ProjQuotientChartIdeal.Graded
import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.DegreeTwoComplete

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)
open Stacks.AlgebraicGeometry.ProjBaseChange (polynomialComparison)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open Stacks.AmpleProjectiveImmersion (projectiveSpaceTwistingSheaf)
open Stacks.ProjectiveSpaceModuli (projectiveSpaceCoordSection)

universe u

namespace DelPezzo

/-- A basis of the actual sections of L gives a closed plane embedding, and the
embedded scheme is the Proj of a single nonzero homogeneous cubic over k. Both
the identification in the plane and its compatibility over Spec k are recorded. -/
def HasCompletePlaneCubicPresentation {k : Type u} [Field k] {Z : Scheme.{u}}
    (s : Z ⟶ Spec (.of k)) (L : Z.Modules) : Prop :=
  letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap s)
  let S := Spec (.of k)
  ∃ (b : Module.Basis (Fin 3) k Γ(L, ⊤)) (φ : Z ⟶ projectiveSpaceOver 2 S)
    (e : (Scheme.Modules.pullback φ).obj (projectiveSpaceTwistingSheaf 2 S) ≅ L),
    IsClosedImmersion φ ∧ φ ≫ Stacks.Tag01VT.projectiveSpaceHom 2 S = s ∧
    (∀ j : Fin 3, e.hom.app ⊤ (pullbackGlobalSections φ (projectiveSpaceTwistingSheaf 2 S)
      (projectiveSpaceCoordSection 2 S j)) = b j) ∧
    ∃ (F : MvPolynomial (Fin 3) k) (_ : F ≠ 0) (hF : F.IsHomogeneous 3)
      (w : Z ≅ Stacks.Models.PlaneCurveModel.scheme F hF),
      w.hom ≫ Stacks.Models.PlaneCurveModel.embedding F hF = φ ≫ (polynomialComparison k 2).iso.hom ∧
      w.hom ≫ Stacks.Models.PlaneCurveModel.toSpec F hF = s

/-- A degree-three line bundle on an integral proper curve of arithmetic genus
one over an algebraically closed field gives the actual plane cubic. Smoothness
of the curve is unnecessary for degree-two separation or the plane genus formula. -/
theorem completePlaneCubicPresentation_of_genus_one_degree_three
    {k : Type u} [Field k] [IsAlgClosed k] {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k))
    [IsProper s] [IsCurve k s] (L : Z.Modules)
    [hL : SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
    (hg : genus s = 1)
    (hd : invertibleCurveDegree k s (IsCurve.topologicalKrullDim_eq_one (k := k) (f := s)).le L = 3) :
    HasCompletePlaneCubicPresentation s L := by
  classical
  let hdZ := IsCurve.topologicalKrullDim_eq_one (k := k) (f := s)
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) := structureSheaf_global_constants s
  let situation : CohenMacaulayCurveSituation.{u} := { k := k, X := Z, f := s, dimension_one := hdZ }
  have hsep : SurjectsOnDegreeTwo s L :=
    situation.surjectsOnDegreeTwo_of_two_mul_genus_add_one_le L (show
      2 * (genus s : ℤ) + 1 ≤ invertibleCurveDegree k s hdZ.le L by rw [hg, hd]; decide)
  letI : Subsingleton (cohomologyOverField k s L 1) := ModuleCat.subsingleton_of_isZero
    (isZero_cohomologyOverField_one_of_two_mul_genus_sub_one_le_invertibleCurveDegree k s L hL
      (by rw [hg, hd]; decide))
  have rr := finrank_sub_finrank_eq_invertibleCurveDegree_add_genus k s hdZ.le L
  have h₁ : Module.finrank k (cohomologyOverField k s L 1) = 0 := Module.finrank_zero_of_subsingleton
  rw [h₁, Nat.cast_zero, sub_zero, hd, hg] at rr
  letI : Module k Γ(L, ⊤) := Module.compHom _ (baseRingMap s)
  letI : Module.Finite k Γ(L, ⊤) := moduleFinite_sections_of_isProper s L
  have hfin : Module.finrank k Γ(L, ⊤) = 3 := by
    have he : Module.finrank k (cohomologyOverField k s L 0) = Module.finrank k Γ(L, ⊤) :=
      (cohomologyOverFieldZeroIsoSections k s L).toLinearEquiv.finrank_eq
    omega
  let b : Module.Basis (Fin 3) k Γ(L, ⊤) := Module.finBasisOfFinrankEq k Γ(L, ⊤) hfin
  have spans (y : Γ(L, ⊤)) : y ∈ Submodule.span k (Set.range fun i : ULift.{u} (Fin 3) => b i.down) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨ULift.up i, rfl⟩) (b.mem_span y)
  have generated : Stacks.ProjectiveFromSections.GeneratesStalks (fun j : Fin 3 => b j) := by
    rw [← Stacks.ProjectiveFromSections.generatesStalks_ulift_iff]
    exact generatesStalks_of_span_eq_top s L _ spans (generatesStalks_id_of_surjectsOnDegreeTwo s L hsep)
  let S := Spec (.of k)
  let φ := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (fun j : Fin 3 => b j) generated s
  have hφ : φ ≫ Stacks.Tag01VT.projectiveSpaceHom 2 S = s :=
    Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ generated s
  obtain ⟨e, he⟩ := Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver
    (fun j : Fin 3 => b j) generated s
  letI : IsProper (Stacks.Tag01VT.projectiveSpaceHom 2 S) := projectiveSpaceOver_isProper 2 S
  letI : IsClosedImmersion φ := isClosedImmersion_of_pinned_of_span s
    (Stacks.Tag01VT.projectiveSpaceHom 2 S) φ hφ (projectiveSpaceTwistingSheaf 2 S) L e
    (fun j : ULift.{u} (Fin 3) => projectiveSpaceCoordSection 2 S j.down)
    (fun j : ULift.{u} (Fin 3) => b j.down)
    (fun j => by rw [← pullbackGlobalSections_eq_pullbackSectionTop]; exact he j.down) spans hsep
  let j := φ ≫ (polynomialComparison k 2).iso.hom
  have hj : j ≫ projToSpecCoeff k 2 = s :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (polynomialComparison k 2).toBase).trans hφ)
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (φ ≫ (polynomialComparison k 2).iso.hom))
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian s
  have hequi : ∀ W ∈ irreducibleComponents Z, topologicalKrullDim W = 1 := by
    intro W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Z).isHomeomorph).trans hdZ
  let C := ProjectiveSpectrum.Proj.planeCurveData k j (PlaneConic.hasNoEmbeddedPoints_of_isIntegral Z) hequi
  have hcurve : genus (j ≫ projToSpecCoeff k 2) = (C.deg - 1) * (C.deg - 2) / 2 :=
    ProjectiveSpectrum.Proj.genus_planeCurve C
  rw [hj, hg] at hcurve
  have hdC : C.deg = 3 := by
    by_contra hne
    by_cases hsmall : C.deg ≤ 2
    · rw [show C.deg - 2 = 0 by omega, mul_zero] at hcurve
      omega
    · have hlarge : 4 ≤ C.deg := by omega
      have hproduct : 6 ≤ (C.deg - 1) * (C.deg - 2) :=
        Nat.mul_le_mul (show 3 ≤ C.deg - 1 by omega) (show 2 ≤ C.deg - 2 by omega)
      omega
  have hF : C.F.IsHomogeneous 3 := by
    have hh : C.F.IsHomogeneous C.deg := (MvPolynomial.mem_homogeneousSubmodule _ _).1 C.isHomogeneous
    rwa [hdC] at hh
  let I := Stacks.Models.PlaneCurveModel.equationIdeal C.F hF
  let i := Stacks.Models.PlaneCurveModel.embedding C.F hF
  letI : IsProper (projToSpecCoeff k 2) := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 2
  letI : CompactSpace (AlgebraicGeometry.Proj (polyGrading k 2)) :=
    QuasiCompact.compactSpace_of_compactSpace (projToSpecCoeff k 2)
  have hker : j.ker = i.ker := Stacks.ProjChartKerQuotient.ker_eq_ker_projMap_quotientMk
    (polyGrading k 2) j I C.span_eq.symm
      (Proj.irrelevant_le_map_of_surjective _ (Stacks.HomogeneousIdeal.surjective_quotientMk _))
  let w := IsClosedImmersion.lift i j hker.ge
  letI : IsIso w := IsClosedImmersion.isIso_lift i j hker.symm
  have hw : w ≫ i = j := IsClosedImmersion.lift_fac _ _ hker.ge
  exact ⟨b, φ, e, inferInstance, hφ, he, C.F, C.F_ne_zero, hF, asIso w, hw,
    (Category.assoc w i _).symm.trans ((congrArg (· ≫ projToSpecCoeff k 2) hw).trans hj)⟩

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- Any anticanonical prime on the surface has arithmetic genus one. The degree
of its restricted anticanonical bundle is K², even if this prime is singular. -/
theorem anticanonicalPrime_genus_and_degree (K : Divisor A.X) (hK : A.IsCanonical K)
    (R : MMP.Mori.PrimeDivisor A.X) (hR : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K)) :
    genus (R.idealSheaf.subschemeι ≫ A.s) = 1 ∧ A.primeDegree (Finsupp.single R 1) R = A.divisorPair K K := by
  let H : Divisor A.X := Finsupp.single R 1
  let s := R.idealSheaf.subschemeι ≫ A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let hc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm
  have hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral R.idealSheaf.subscheme := hC.1
  letI : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) := structureSheaf_global_constants s
  letI := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit k s
  have hsk : A.primeDegree K R = -A.divisorPair K K := by
    rw [← A.divisorPair_single_eq_primeDegree R K, A.divisorPair_eq_of_linearlyEquivalent hR, A.divisorPair_neg_left]
  have hsq : A.primeDegree H R = A.divisorPair K K := by
    change A.primeDegree (Finsupp.single R 1) R = A.divisorPair K K
    rw [← A.divisorPair_single_eq_primeDegree R (Finsupp.single R 1), A.divisorPair_eq_of_linearlyEquivalent hR,
      A.divisorPair_neg_left, A.divisorPair_comm K (Finsupp.single R 1), A.divisorPair_single_eq_primeDegree, hsk, neg_neg]
  have num (D : Divisor A.X) : MMP.Mori.IsIntersectionNumber A.s (Divisor.toQDivisor D) R.idealSheaf
      (A.primeDegree D R : ℚ) :=
    (isIntersectionNumber_iff_integerDegree A.s R.idealSheaf hC.2.le D (hc D) _).2 rfl
  obtain ⟨adj, _, _⟩ := (MMP.Mori.intersectionNumber_projection_and_surface_curve k).2.1 A.s sm A.surface.2.2 K hK R
  rw [map_add] at adj
  have hrat := (MMP.Flips.isIntersectionNumber_add (num K) (num H)).unique adj
  have hint : A.primeDegree K R + A.primeDegree H R = 2 * MMP.Mori.arithmeticGenus s - 2 := by exact_mod_cast hrat
  have he := eulerCharacteristic_unit_eq_one_sub_genus k s hC.2.le
  rw [hsk, hsq, MMP.Mori.arithmeticGenus, he] at hint
  exact ⟨by change genus s = 1; omega, hsq⟩

/-- The chosen integral anticanonical member on a degree-three surface is a plane
cubic with its actual hyperplane bundle, scheme and ground-field morphism. -/
theorem anticanonicalPrime_completePlaneCubic (K : Divisor A.X) (hK : A.IsCanonical K)
    (hd : A.divisorPair K K = 3) (R : MMP.Mori.PrimeDivisor A.X)
    (hR : Divisor.LinearlyEquivalent (Finsupp.single R 1 : Divisor A.X) (-K)) :
    HasCompletePlaneCubicPresentation (R.idealSheaf.subschemeι ≫ A.s)
      ((Scheme.Modules.pullback R.idealSheaf.subschemeι).obj (Divisor.divisorialSheaf (Finsupp.single R 1 : Divisor A.X))) := by
  let H : Divisor A.X := Finsupp.single R 1
  let s := R.idealSheaf.subschemeι ≫ A.s
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm H).isInvertibleModule_divisorialSheaf
  have hC := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two A.surface.1.toIsVariety A.surface.2.2 R
  letI : IsIntegral R.idealSheaf.subscheme := hC.1
  letI : IsCurve k s := (isCurve_iff k s).mpr ⟨{ }, hC.2⟩
  obtain ⟨hg, hdeg⟩ := A.anticanonicalPrime_genus_and_degree K hK R hR
  exact completePlaneCubicPresentation_of_genus_one_degree_three s
    ((Scheme.Modules.pullback R.idealSheaf.subschemeι).obj H.divisorialSheaf) hg (hdeg.trans hd)

end CastelnuovoSurface
end DelPezzo
