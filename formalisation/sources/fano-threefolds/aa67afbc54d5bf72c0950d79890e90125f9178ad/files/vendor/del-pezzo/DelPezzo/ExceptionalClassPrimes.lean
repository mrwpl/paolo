import DelPezzo.MinimalDelPezzoMembers

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori (Divisor)

universe u
namespace DelPezzo.CastelnuovoSurface

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (A : CastelnuovoSurface k)
variable [AlgebraicGeometry.IsProjectiveVariety k A.s] [Smooth A.s]
variable [IsLocallyNoetherian A.X] [IsNormal A.X] [CompactSpace A.X]

/-- An effective divisor with anticanonical degree one consists of one prime
with coefficient one, since every nonzero effective residual has positive degree. -/
theorem exists_reduced_prime_of_anticanonical_degree_one (K Z : Divisor A.X)
    (neg : ∀ P, A.primeDegree K P < 0) (hz : 0 ≤ Z) (degree : A.divisorPair Z K = -1) :
    ∃ P : MMP.Mori.PrimeDivisor A.X, Z = Finsupp.single P 1 := by
  classical
  obtain ⟨P, part, hp⟩ := A.exists_negative_prime_le_effective Z K hz (by omega)
  refine ⟨P, ?_⟩
  by_contra different
  have residual := A.divisorPair_neg_of_primeDegrees_neg K (Z - Finsupp.single P 1) neg
    (sub_nonneg.mpr part) (sub_ne_zero.mpr different)
  rw [A.divisorPair_sub_left, degree, A.divisorPair_single_eq_primeDegree] at residual
  omega

/-- For an integral prime, arithmetic adjunction characterises the geometric
minus-one condition by its square and its intersection with a canonical divisor. -/
theorem isMinusOneCurve_iff_divisorPairs (K : Divisor A.X) (hK : A.IsCanonical K)
    (P : MMP.Mori.PrimeDivisor A.X) :
    MMP.Mori.IsMinusOneCurve A.s P ↔
      A.divisorPair (Finsupp.single P 1) (Finsupp.single P 1) = -1 ∧
      A.divisorPair (Finsupp.single P 1) K = -1 := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  let E : Divisor A.X := Finsupp.single P 1
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cE := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm E
  constructor
  · intro minus
    have self : A.divisorPair E E = -1 :=
      surfacePair_prime_self_eq_neg_one A.s sm A.surface.2.2 P minus cE
    have selfDegree : A.primeDegree E P = -1 :=
      (A.divisorPair_single_eq_primeDegree P E).symm.trans self
    have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
      A.surface.1.toIsVariety A.surface.2.2 P
    letI : IsIntegral P.idealSheaf.subscheme := curve.1
    obtain ⟨e, he⟩ := minus.2.1
    have rational : MMP.Mori.IsSmoothRationalCurve A.s P.idealSheaf :=
      ⟨⟨curve, minus.1, e.hom, he, inferInstance, MMP.Mori.isBirationalMorphism_of_isIso e.hom⟩,
        e, he⟩
    have adj := (A.prime_adjunction_projectiveLine_iff K hK P).2.mpr rational
    change A.primeDegree K P + A.primeDegree E P = -2 at adj
    exact ⟨self, (A.divisorPair_single_eq_primeDegree P K).trans (by omega)⟩
  · rintro ⟨self, canonical⟩
    have es : A.primeDegree E P = -1 := (A.divisorPair_single_eq_primeDegree P E).symm.trans self
    have ek : A.primeDegree K P = -1 := (A.divisorPair_single_eq_primeDegree P K).symm.trans canonical
    exact A.isMinusOneCurve_of_canonical_negative_self_negative K P hK (by omega)
      (show A.primeDegree E P < 0 by omega)

/-- Distinct integral primes have nonnegative integer intersection on the surface. -/
theorem divisorPair_distinct_primes_nonneg (P Q : MMP.Mori.PrimeDivisor A.X) (h : P ≠ Q) :
    0 ≤ A.divisorPair (Finsupp.single P 1) (Finsupp.single Q 1) := by
  letI : MMP.Mori.IsVariety k A.s := A.surface.1.toIsVariety
  letI : IsProper A.s := isProper_of_isProjectiveMorphism _ A.surface.1.isProjective
  let sm := (MMP.Mori.isSmoothScheme_iff A.s).2 A.surface.2.1
  let cQ := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme sm (Finsupp.single Q 1 : Divisor A.X)
  letI := cQ.isInvertibleModule_divisorialSheaf
  have curve := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    A.surface.1.toIsVariety A.surface.2.2 P
  have meet := surfacePair_prime_nonneg A.s sm A.surface.2.2 Q P h cQ
  rw [properCurve_degree_eq_prime_degree A.s P _ rfl curve.2.le] at meet
  rw [A.divisorPair_single_eq_primeDegree P (Finsupp.single Q 1)]
  exact meet

end DelPezzo.CastelnuovoSurface
