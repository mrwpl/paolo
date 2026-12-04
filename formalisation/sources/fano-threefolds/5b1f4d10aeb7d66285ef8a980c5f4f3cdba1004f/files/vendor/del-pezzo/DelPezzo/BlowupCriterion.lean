import DelPezzo.BlowupCriterionEquationTransform
import DelPezzo.BlowupCriterionTransforms
import DelPezzo.BlowupCriterionIncidence
import DelPezzo.BlowupCriterionNakai

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor)
open scoped BigOperators

universe u
namespace DelPezzo
namespace BlowupCriterion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Intersection numbers of the actual strict transform of a degree-d plane
prime. The anticanonical degree is 3d minus its original marked multiplicities,
and the square is d² minus the sum of their squares. -/
theorem primeTransform_plane_intersections {B : CastelnuovoSurface k}
    {K : Divisor (polynomialPlaneSurface k).X} (hK : (polynomialPlaneSurface k).IsCanonical K)
    {L : Divisor B.X} {S : Finset (polynomialPlaneSurface k).X} {g : B.X ⟶ (polynomialPlaneSurface k).X}
    {C : MMP.Mori.PrimeDivisor (polynomialPlaneSurface k).X} {Q : MMP.Mori.PrimeDivisor B.X}
    (data : PrimeTransformData (polynomialPlaneSurface k) B K L S g C Q) :
    let d := planePrimeDegree k C
    let m := planeMultiplicity k C
    B.primeDegree L Q = -3*d + S.sum m ∧
      B.primeDegree (-L) Q = 3*d - S.sum m ∧
      B.primeDegree (Finsupp.single Q 1) Q = d^2 - ∑ p ∈ S, (m p)^2 := by
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : Smooth B.s := B.surface.2.1
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular B.X (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  let d := planePrimeDegree k C
  let m := planeMultiplicity k C
  obtain ⟨kdeg, self⟩ := planePrime_intersections k C K hK
  have can : B.primeDegree L Q = -3 * d + S.sum m :=
    data.canonical.trans (congrArg (· + S.sum m) kdeg)
  refine ⟨can, ?_, data.self.trans (congrArg (· - ∑ p ∈ S, (m p)^2) self)⟩
  calc
    B.primeDegree (-L) Q = B.divisorPair (Finsupp.single Q 1) (-L) :=
      (B.divisorPair_single_eq_primeDegree Q (-L)).symm
    _ = -B.divisorPair (Finsupp.single Q 1) L := B.divisorPair_neg_right _ _
    _ = -(-3*d + S.sum m) := congrArg Neg.neg ((B.divisorPair_single_eq_primeDegree Q L).trans can)
    _ = _ := by ring

/-- Adjunction for the strict transform, with all multiplicities taken on the
original plane, bounds the sum of the local genus contributions. -/
theorem primeTransform_genus_bound {B : CastelnuovoSurface k}
    {K : Divisor (polynomialPlaneSurface k).X} (hK : (polynomialPlaneSurface k).IsCanonical K)
    {L : Divisor B.X} (hL : B.IsCanonical L)
    {S : Finset (polynomialPlaneSurface k).X} {g : B.X ⟶ (polynomialPlaneSurface k).X}
    {C : MMP.Mori.PrimeDivisor (polynomialPlaneSurface k).X} {Q : MMP.Mori.PrimeDivisor B.X}
    (data : PrimeTransformData (polynomialPlaneSurface k) B K L S g C Q) :
    ∑ p ∈ S, planeMultiplicity k C p * (planeMultiplicity k C p - 1) ≤
      (planePrimeDegree k C - 1) * (planePrimeDegree k C - 2) := by
  let d := planePrimeDegree k C
  let m := planeMultiplicity k C
  obtain ⟨can, _, sq⟩ := primeTransform_plane_intersections hK data
  have adj := (B.prime_adjunction_projectiveLine_iff L hL Q).1
  change B.primeDegree L Q + B.primeDegree (Finsupp.single Q 1) Q < 0 ↔
    B.primeDegree L Q + B.primeDegree (Finsupp.single Q 1) Q = -2 at adj
  have low : -2 ≤ B.primeDegree L Q + B.primeDegree (Finsupp.single Q 1) Q := by omega
  rw [can, sq] at low
  have diff : (∑ p ∈ S, m p * (m p - 1)) = (∑ p ∈ S, (m p)^2) - S.sum m := by
    calc
      _ = ∑ p ∈ S, ((m p)^2 - m p) := Finset.sum_congr rfl fun p _ => by ring
      _ = _ := Finset.sum_sub_distrib (s := S) (fun p => (m p)^2) m
  change ∑ p ∈ S, m p * (m p - 1) ≤ (d - 1) * (d - 2)
  rw [diff]
  linarith only [low]

end BlowupCriterion
open BlowupCriterion

/-- Book Theorem 2.17. The blowup of the reduced union of at most eight closed
plane points is del Pezzo precisely for the three homogeneous incidence conditions. -/
theorem blowupCriterionStatement_proved : BlowupCriterionStatement.{u} := by
  intro k _ _ _ S hp hcard
  let A := polynomialPlaneSurface k
  let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
  let s := blowUpToBase I ≫ projToSpecCoeff k 2
  have hs := OrdinaryCentres.finiteBlowup_isSurface (projToSpecCoeff k 2)
    (polynomialPlane_isSmoothProjectiveIntegralSurface k) S (OrdinaryCentres.closed_finset S hp) hp
  letI : AlgebraicGeometry.IsProjectiveVariety k s := hs.1
  letI : Smooth s := hs.2.1
  letI : IsLocallyNoetherian (blowUp I) := LocallyOfFiniteType.isLocallyNoetherian s
  letI : IsNormal (blowUp I) := isNormal_of_isRegular _ (isRegular_of_smooth_over_field s)
  letI : CompactSpace (blowUp I) := QuasiCompact.compactSpace_of_compactSpace s
  change IsDelPezzoSurface s ↔ PlaneGeneralPosition k S
  obtain ⟨K, hK⟩ := A.exists_canonicalRepresentative
  obtain ⟨B, g, e, L, overBase, he, hL, classify, lift⟩ := exists_finite_prime_model A K hK S hp
  have triangle : e.hom ≫ s = B.s := by
    exact (Category.assoc e.hom (blowUpToBase I) A.s).symm.trans
      ((congrArg (· ≫ A.s) he).trans overBase)
  have sq := canonicalSquareIsoSurface B.s s B.surface hs e triangle
    (planeBlowup_canonicalSquare k S (OrdinaryCentres.closed_finset S hp) hp)
  have pos : 0 < (9 : ℤ) - S.card := by omega
  have nakai := intrinsicAmple_iff_canonicalPrimeDegrees_neg B L hL sq pos
  constructor
  · rintro ⟨_, ample⟩
    have upstairs := intrinsicAnticanonicalAmple_of_iso e s hs ((surface_anticanonical_iff_intrinsic s hs).1 ample)
    rw [triangle] at upstairs
    have neg := nakai.1 upstairs
    apply generalPosition_of_planePrime_bound k S
    intro C
    obtain ⟨Q, ht⟩ := lift C
    have value : B.primeDegree L Q = -3 * planePrimeDegree k C + ∑ p ∈ S, planeMultiplicity k C p :=
      (primeTransform_plane_intersections hK ht).1
    have := neg Q
    omega
  · intro gp
    have ample : IntrinsicAnticanonicalAmple B.s := by
      apply nakai.2
      intro Q
      obtain hexc | ⟨C, data⟩ := classify Q
      · rw [hexc.2]; decide
      · have genus := primeTransform_genus_bound hK hL data
        have bound := planePrime_bound_of_generalPosition k S hcard gp C genus
        have value : B.primeDegree L Q = -3 * planePrimeDegree k C + ∑ p ∈ S, planeMultiplicity k C p :=
          (primeTransform_plane_intersections hK data).1
        omega
    have hback := intrinsicAnticanonicalAmple_of_iso e.symm B.s B.surface ample
    have inv : e.inv ≫ B.s = s := e.inv_comp_eq.mpr triangle.symm
    rw [show e.symm.hom ≫ B.s = s from inv] at hback
    exact ⟨hs, (surface_anticanonical_iff_intrinsic s hs).2 hback⟩

end DelPezzo
