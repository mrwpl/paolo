import DelPezzo.BlowupCriterionPointGeometry
import DelPezzo.CastelnuovoResidualBlowup
import DelPezzo.ContractionCurvePositivity

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor inverseTransformPrimeDivisor)
open MMP.Threefold.Resolution
open Stacks.ResolutionOfSurfaces (pointBlowUp pointBlowUpToBase)

universe u

namespace DelPezzo.BlowupCriterion

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

section Degrees

variable (A : CastelnuovoSurface k) [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

private theorem degree_as_pair (P : MMP.Mori.PrimeDivisor A.X) (D : Divisor A.X) :
    A.divisorPairLeftHom (Finsupp.single P 1) D = A.primeDegree D P :=
  (A.divisorPair_comm D (Finsupp.single P 1)).trans (A.divisorPair_single_eq_primeDegree P D)

private theorem primeDegree_as_proper (D : Divisor A.X) (P : MMP.Mori.PrimeDivisor A.X)
    (c : D.IsCartier) :
    letI := c.isInvertibleModule_divisorialSheaf
    A.primeDegree D P = (properCurveOfPrime A.s A.surface.2.2 P).degree k D.divisorialSheaf := by
  letI := c.isInvertibleModule_divisorialSheaf
  have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  exact (properCurve_degree_eq_prime_degree A.s P _ rfl hP.2.le D.divisorialSheaf).symm

private theorem selfNumber_iff (P : MMP.Mori.PrimeDivisor A.X) (n : ℤ) :
    MMP.Mori.IsIntersectionNumber A.s (Finsupp.single P 1) P.idealSheaf (n : ℚ) ↔
      A.primeDegree (Finsupp.single P 1) P = n := by
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  rw [← A.divisorPair_single_eq_primeDegree P (Finsupp.single P 1)]
  exact prime_selfIntersectionNumber_iff_surfacePair A.s sm A.surface.2.2 P n

end Degrees

/-- Numerical information for both kinds of primes on the actual point blowup.
The strict transforms are identified by MMP's Option-valued operation. -/
structure PointPrimeNumbers (A : CastelnuovoSurface k) (K : Divisor A.X) (p : A.X)
    (hp : IsClosed ({p} : Set A.X)) (E : MMP.Mori.PrimeDivisor (pointBlowUp hp))
    (L : Divisor (pointBlowUp hp)) : Prop where
  exceptionalIdeal : E.idealSheaf = AlgebraicGeometry.exceptionalIdeal (quadricPointIdeal p hp)
  canonical : (A.pointBlowup p hp).IsCanonical L
  exceptionalImage : pointBlowUpToBase hp E.genericPoint = p
  exceptionalDegree : (A.pointBlowup p hp).primeDegree L E = -1
  lift : ∀ P : MMP.Mori.PrimeDivisor A.X, ∃ Q : MMP.Mori.PrimeDivisor (pointBlowUp hp),
    inverseTransformPrimeDivisor (pointBlowUpToBase hp) P = some Q
  degrees : ∀ (P : MMP.Mori.PrimeDivisor A.X) (Q : MMP.Mori.PrimeDivisor (pointBlowUp hp)),
    inverseTransformPrimeDivisor (pointBlowUpToBase hp) P = some Q →
    (A.pointBlowup p hp).primeDegree L Q = A.primeDegree K P + ((P.multiplicityAt p).toNat : ℤ) ∧
    (A.pointBlowup p hp).primeDegree (Finsupp.single Q 1) Q =
      A.primeDegree (Finsupp.single P 1) P - ((P.multiplicityAt p).toNat : ℤ) ^ 2

/-- For a fixed canonical representative downstairs, its pullback plus the exceptional
prime is canonical. Its degrees and the strict-transform self-degrees keep the original
local multiplicity, also when this multiplicity vanishes. -/
theorem exists_point_prime_numbers (A : CastelnuovoSurface k) (K : Divisor A.X)
    (hK : A.IsCanonical K) (p : A.X) (hp : IsClosed ({p} : Set A.X)) :
    ∃ (E : MMP.Mori.PrimeDivisor (pointBlowUp hp)) (L : Divisor (pointBlowUp hp)),
      PointPrimeNumbers A K p hp E L := by
  classical
  let B := A.pointBlowup p hp
  let f : B.X ⟶ A.X := pointBlowUpToBase hp
  letI : AlgebraicGeometry.IsProjectiveVariety k A.s := A.surface.1
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : Smooth A.s := A.surface.2.1
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  letI : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.s
  letI : IsNormal A.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field A.s)
  letI : CompactSpace A.X := QuasiCompact.compactSpace_of_compactSpace A.s
  letI : AlgebraicGeometry.IsProjectiveVariety k B.s := B.surface.1
  letI : MMP.Mori.IsVariety k B.s := B.surface.1.toIsVariety
  letI : Smooth B.s := B.surface.2.1
  letI : IsProper B.s := isProper_of_isProjectiveMorphism _ B.surface.1.isProjective
  letI : LocallyOfFiniteType B.s := B.surface.1.toIsVariety.toLocallyOfFiniteType
  letI : QuasiCompact B.s := B.surface.1.toIsVariety.toQuasiCompact
  letI : IsLocallyNoetherian B.X := LocallyOfFiniteType.isLocallyNoetherian B.s
  letI : IsNormal B.X := isNormal_of_isRegular _ (isRegular_of_smooth_over_field B.s)
  letI : CompactSpace B.X := QuasiCompact.compactSpace_of_compactSpace B.s
  letI : IsLocallyNoetherian (pointBlowUp hp) := ‹IsLocallyNoetherian B.X›
  letI : IsNormal (pointBlowUp hp) := ‹IsNormal B.X›
  letI : CompactSpace (pointBlowUp hp) := ‹CompactSpace B.X›
  letI : QuasiCompact (pointBlowUpToBase hp ≫ A.s) := B.surface.1.toIsVariety.toQuasiCompact
  obtain ⟨_, _, _, pr, bir, _, E, hE, _, hminus⟩ :=
    isProjective_blowUpToBase_vanishingIdeal_singleton_and_isMinusOneCurve
      A.s A.surface.1.toIsVariety A.surface.2.2 hp
  letI : IsProper f := pr.isProper
  letI : IsDominant f := bir.isDominant
  letI : Surjective (pointBlowUpToBase hp) :=
    surjective_of_isDominant_of_isClosed_range f f.isClosedMap.isClosed_range
  let smA := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let smB := (MMP.Mori.isSmoothScheme_iff B.s).2 B.surface.2.1
  let ca := isCartier_of_isSmoothScheme smA
  let cb := isCartier_of_isSmoothScheme smB
  let avoids (D : Divisor A.X) := blowUpToBase_componentGenericPoint_notMem_supp
    A.surface.1.toIsVariety A.surface.2.2 hp D
  let pull (D : Divisor A.X) : Divisor B.X := Divisor.pullback (f := f) D (ca D) (avoids D)
  let F : Divisor B.X := Finsupp.single E 1
  have iso (D : Divisor A.X) :
      (pull D).divisorialSheaf ≅ (Scheme.Modules.pullback f).obj D.divisorialSheaf :=
    (Divisor.isPullback_pullback (f := f) (ca D) (avoids D)).divisorialSheafIso (hBc := ca D)
  have hη : f E.genericPoint = p := by
    apply (mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE _).1
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have contracted : (properCurveOfPrime B.s B.surface.2.2 E).IsContractedBy f := by
    intro x hx
    have mem : x ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure E]
      exact hx
    exact ((mem_support_iff_of_idealSheaf_eq_exceptionalIdeal hp hE x).1 mem).trans hη.symm
  have pullOnE (D : Divisor A.X) : B.primeDegree (pull D) E = 0 := by
    letI := (ca D).isInvertibleModule_divisorialSheaf
    letI := (cb (pull D)).isInvertibleModule_divisorialSheaf
    letI := AlgebraicGeometry.isInvertible_pullbackObj f D.divisorialSheaf
    rw [primeDegree_as_proper B (pull D) E (cb _), properCurve_degree_iso B.s _ (iso D)]
    exact MMP.Mori.ProperCurve.degree_pullback_eq_zero_of_isContractedBy f rfl _ contracted _
  have eSelf : B.primeDegree F E = -1 :=
    (B.divisorPair_single_eq_primeDegree E F).symm.trans
      (surfacePair_prime_self_eq_neg_one B.s smB B.surface.2.2 E hminus (cb F))
  have add (D H : Divisor B.X) (Q : MMP.Mori.PrimeDivisor B.X) :
      B.primeDegree (D + H) Q = B.primeDegree D Q + B.primeDegree H Q := by
    simp only [← degree_as_pair B Q, map_add]
  refine ⟨E, pull K + F, hE, ?_, hη, ?_, ?_, ?_⟩
  · exact isCanonicalDivisor_pullback_add_single_blowUp_singleton
      A.surface.1.toIsVariety smA A.surface.2.2 hp hE hK
  · exact (add (pull K) F E).trans ((congrArg₂ (· + ·) (pullOnE K) eSelf).trans (zero_add _))
  · intro P
    obtain ⟨Q, hQ, _, _⟩ := exists_primeTransform_blowUp_singleton A.s A.surface.1.toIsVariety
      A.surface.2.2 hp E hE P
    exact ⟨Q, hQ⟩
  · intro P Q hQ
    let C : Divisor A.X := Finsupp.single P 1
    let T : Divisor B.X := Finsupp.single Q 1
    let m : ℤ := (P.multiplicityAt p).toNat
    let G : Divisor B.X := Finsupp.single E m
    have single : m • F = G :=
      (Finsupp.smul_single m E (1 : ℤ)).trans
        (congrArg (Finsupp.single E) (show m • (1 : ℤ) = m by rw [smul_eq_mul, mul_one]))
    have trans : pull C = T + m • F := by
      refine Eq.trans (b := T + G) ?_ (congrArg (fun V : Divisor B.X => T + V) single.symm)
      have raw := pullback_single_blowUp_singleton A.surface.1.toIsVariety smA A.surface.2.2 hp hE P
      simp only [MMP.Mori.inverseTransformDivisor_single_of_eq_some hQ] at raw
      exact raw
    have sumE := congrArg (B.divisorPairLeftHom (Finsupp.single E 1)) trans
    rw [map_add, map_zsmul] at sumE
    simp only [smul_eq_mul, degree_as_pair B E, pullOnE, eSelf] at sumE
    have meet : B.primeDegree F Q = m := by
      have comm : B.primeDegree F Q = B.primeDegree T E :=
        (B.divisorPair_single_eq_primeDegree Q F).symm.trans
          ((B.divisorPair_comm T F).trans (B.divisorPair_single_eq_primeDegree E T))
      rw [comm]
      linarith
    have hmap := map_genericPoint_of_inverseTransformPrimeDivisor_eq_some hQ
    have kq : B.primeDegree (pull K) Q = A.primeDegree K P := by
      letI := (ca K).isInvertibleModule_divisorialSheaf
      letI := (cb (pull K)).isInvertibleModule_divisorialSheaf
      letI := AlgebraicGeometry.isInvertible_pullbackObj f K.divisorialSheaf
      rw [primeDegree_as_proper B (pull K) Q (cb _), primeDegree_as_proper A K P (ca _),
        properCurve_degree_iso B.s _ (iso K)]
      exact properCurve_degree_pullback_of_biregular B.s A.s f rfl
        (properCurveOfPrime B.s B.surface.2.2 Q) (properCurveOfPrime A.s A.surface.2.2 P)
        hmap.1 hmap.2 K.divisorialSheaf
    refine ⟨(add (pull K) F Q).trans (congrArg₂ (· + ·) kq meet), ?_⟩
    obtain ⟨Q', hQ', hn⟩ := pointBlowUp_strictTransform_selfIntersection A.s A.surface.2.2
      hp P (A.primeDegree C P) ((selfNumber_iff A P _).2 rfl)
    have hQQ : Q' = Q := Option.some.inj (hQ'.symm.trans hQ)
    subst Q'
    exact (selfNumber_iff B Q _).1 hn

end DelPezzo.BlowupCriterion
