import DelPezzo.MinimalDelPezzoIsomorphism
import DelPezzo.MinimalDelPezzoLinearSystem
import DelPezzo.MinimalDelPezzoRationalPrime
import DelPezzo.MinimalDelPezzoRuling
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Product

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor)

universe u

namespace DelPezzo

noncomputable section

/-- The fibre product of the two polynomial projective lines is a smooth
projective integral surface over the original algebraically closed field. -/
theorem projectiveLineProduct_surface (k : Type u) [Field k] [IsAlgClosed k] :
    IsSmoothProjectiveIntegralSurface
      (pullback.fst (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1) := by
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let p := projToSpecCoeff k 1
  let c := Stacks.AlgebraicGeometry.ProjBaseChange.polynomialComparison k 1
  letI : IsProper p := Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 1
  letI : IsIntegral P := Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj k 1
  letI : AlgebraicGeometry.IsVariety k p := ⟨⟩
  letI : Smooth p := Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff k 1
  letI : Smooth (pullback.fst p p) := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback p p).flip inferInstance
  have hcomp : c.iso.hom ≫ p = (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k)) :=
    c.toBase
  have hP : IsProjective p := IsProjectiveMorphism.isProjective
    (show IsProjectiveMorphism p from ⟨1, c.iso.inv, inferInstance,
      (congrArg (c.iso.inv ≫ ·) hcomp.symm).trans (c.iso.inv_hom_id_assoc p)⟩)
  have hproj : IsProjective (pullback.fst p p ≫ p) :=
    IsProjective.comp (IsProjective.of_isPullback (IsPullback.of_hasPullback p p) hP) hP
  have hdimP : topologicalKrullDim P = 1 :=
    Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := 2) two_pos
  obtain ⟨hv, hd⟩ := isVariety_and_topologicalKrullDim_pullback k p p
  letI : AlgebraicGeometry.IsVariety k (pullback.fst p p ≫ p) := hv
  refine ⟨(isProjectiveVariety_iff_isProjective k _).2 hproj,
    inferInstanceAs (Smooth (pullback.fst p p ≫ p)), ?_⟩
  change topologicalKrullDim (pullback p p : Scheme.{u}) = 2
  change topologicalKrullDim (pullback p p : Scheme.{u}) =
    topologicalKrullDim P + topologicalKrullDim P at hd
  simpa only [hdimP, one_add_one_eq_two] using hd

namespace CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- Two smooth rational primes of square zero meeting once give the actual
product isomorphism, with both pencils as its projections. -/
theorem iso_projectiveLineProduct_of_transverse_primes (hm : A.IsMinimal)
    (F T : MMP.Mori.PrimeDivisor A.X)
    (hf : MMP.Mori.IsSmoothRationalCurve A.s F.idealSheaf)
    (ht : MMP.Mori.IsSmoothRationalCurve A.s T.idealSheaf)
    (hf0 : A.primeDegree (Finsupp.single F 1) F = 0)
    (ht0 : A.primeDegree (Finsupp.single T 1) T = 0)
    (hft : A.divisorPair (Finsupp.single F 1) (Finsupp.single T 1) = 1) :
    ∃ e : A.X ≅ pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1),
      e.hom ≫ pullback.fst (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1 = A.s := by
  obtain ⟨q, hq, ⟨eq⟩⟩ := A.exists_squareZero_prime_pencil F hf hf0
  obtain ⟨r, hr, ⟨er⟩⟩ := A.exists_squareZero_prime_pencil T ht ht0
  let P := AlgebraicGeometry.Proj (polyGrading k 1)
  let p := projToSpecCoeff k 1
  let H : P.Modules := twistingSheaf (polyGrading k 1) 1
  letI : SheafOfModules.IsInvertible P.presheaf P.ringCatSheaf.2 H :=
    Stacks.PicardUFD.isInvertible_twistingSheaf k 1 1
  let a := pullback.fst p p
  let b := pullback.snd p p
  let L := (Scheme.Modules.pullback a).obj H
  let M := (Scheme.Modules.pullback b).obj H
  let f : A.X ⟶ pullback p p := pullback.lift q r (hq.trans hr.symm)
  have hfa : f ≫ a = q := pullback.lift_fst _ _ _
  have hfb : f ≫ b = r := pullback.lift_snd _ _ _
  have hbase : f ≫ a ≫ p = A.s := by rw [← Category.assoc, hfa]; exact hq
  let Fd : Divisor A.X := Finsupp.single F 1
  let Td : Divisor A.X := Finsupp.single T 1
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) Fd).isInvertibleModule_divisorialSheaf
  letI := (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
    ((MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1) Td).isInvertibleModule_divisorialSheaf
  let eF : (Scheme.Modules.pullback f).obj L ≅ Fd.divisorialSheaf :=
    (Scheme.Modules.pullbackComp f a).app H ≪≫ (Scheme.Modules.pullbackCongr hfa).app H ≪≫ eq
  let eT : (Scheme.Modules.pullback f).obj M ≅ Td.divisorialSheaf :=
    (Scheme.Modules.pullbackComp f b).app H ≪≫ (Scheme.Modules.pullbackCongr hfb).app H ≪≫ er
  have hp : surfacePair A.s A.surface.2.2.le ((Scheme.Modules.pullback f).obj L)
      ((Scheme.Modules.pullback f).obj M) = 1 := by
    rw [surfacePair_congr_left A.s A.surface.2.2.le _ eF,
      surfacePair_congr_right A.s A.surface.2.2.le _ eT]
    exact hft
  letI : IsIso f := A.isIso_of_surfacePair_pullback_eq_one hm (a ≫ p)
    (projectiveLineProduct_surface k) f hbase L M hp
  exact ⟨asIso f, hbase⟩

/-- A square-zero smooth rational prime on a minimal del Pezzo surface
gives an isomorphism over k with the product of the two projective lines.
The divisor meeting the ruling once is obtained on this surface by the
integral Picard pairing. -/
theorem iso_projectiveLineProduct_of_square_zero (hm : A.IsMinimal)
    (K : Divisor A.X) (hK : A.IsCanonical K) (c : (-K).IsCartier) (hamp : (-K).IsAmple c)
    (F : MMP.Mori.PrimeDivisor A.X) (hf : MMP.Mori.IsSmoothRationalCurve A.s F.idealSheaf)
    (hf0 : A.primeDegree (Finsupp.single F 1) F = 0) :
    ∃ e : A.X ≅ pullback (projToSpecCoeff k 1) (projToSpecCoeff k 1),
      e.hom ≫ pullback.fst (projToSpecCoeff k 1) (projToSpecCoeff k 1) ≫ projToSpecCoeff k 1 = A.s := by
  let Fd : Divisor A.X := Finsupp.single F 1
  have adj := (A.prime_adjunction_projectiveLine_iff K hK F).2.mpr hf
  change A.primeDegree K F + A.primeDegree (Finsupp.single F 1) F = -2 at adj
  have ff : A.divisorPair Fd Fd = 0 := (A.divisorPair_single_eq_primeDegree F Fd).trans hf0
  have fk : A.divisorPair Fd K = -2 :=
    (A.divisorPair_single_eq_primeDegree F K).trans (by omega)
  obtain ⟨D, hD⟩ := A.exists_divisor_pair_eq_one_of_square_zero K hK Fd ff fk
  obtain ⟨T, ht0, ht, hft⟩ := A.exists_transverse_square_zero_rational_prime hm K hK
    (A.primeDegree_neg_of_ample_neg K c hamp) F hf0 fk D hD
  exact A.iso_projectiveLineProduct_of_transverse_primes hm F T hf ht hf0 ht0 hft

end CastelnuovoSurface

end

end DelPezzo
