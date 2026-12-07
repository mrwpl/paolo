import DelPezzo.BlowupCriterionEquationPrimes
import DelPezzo.BlowupCriterionEffectiveTransform
import DelPezzo.BlowupCriterionPointGeometry

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MMP.Mori (Divisor inverseTransformPrimeDivisor inverseTransformDivisor)

universe u
namespace DelPezzo.BlowupCriterion

/-- Every integral curve has its actual strict transform on the blowup of a finite
set of closed points. Its generic point is in the open where the blowup is an isomorphism. -/
theorem finiteBlowup_has_primeTransform {k : Type u} [Field k] [IsAlgClosed k]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) (hY : IsSmoothProjectiveIntegralSurface s)
    (S : Finset Y) (hp : ∀ p ∈ S, IsClosed ({p} : Set Y)) (P : MMP.Mori.PrimeDivisor Y) :
    let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
    ∃ Q : MMP.Mori.PrimeDivisor (blowUp I),
      inverseTransformPrimeDivisor (blowUpToBase I) P = some Q := by
  let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
  have hP : P.genericPoint ∉ (I.support : Set Y) := by
    rw [show (I.support : Set Y) = (S : Set Y) from Scheme.IdealSheafData.coe_support_vanishingIdeal _]
    exact primeGenericPoint_notMem s hY S hp P
  obtain ⟨z, hz⟩ := exists_blowUpToBase_eq_of_notMem_support I hP
  have hu : blowUpToBase I z ∈ MMP.Mori.biregularLocus (blowUpToBase I) :=
    MMP.Mori.le_biregularLocus (isIso_blowUp_restrict_compl_support I) (by rwa [hz])
  have hh : Order.coheight z = 1 := by
    rw [← MMP.Positivity.coheight_map_of_mem_biregularLocus _ hu, hz, P.coheight_genericPoint]
  let Q := AlgebraicGeometry.PrimeDivisor.ofCoheightOne z hh
  have hQ : MMP.Mori.PrimeDivisor.genericPoint Q = z := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _
  refine ⟨Q, MMP.Threefold.Resolution.inverseTransformPrimeDivisor_eq_some_of_map_genericPoint ?_ ?_⟩
  · exact (congrArg (fun x => blowUpToBase I x) hQ).trans hz
  · exact hQ.symm ▸ hu

/-- On the actual blowup, the strict transform of every nonzero positive-degree
equation is a nonzero effective divisor with the original component coefficients. -/
theorem planeEquation_strictTransform {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (S : Finset (AlgebraicGeometry.Proj (polyGrading k 2)))
    (hp : ∀ p ∈ S, IsClosed ({p} : Set (AlgebraicGeometry.Proj (polyGrading k 2))))
    {d : ℕ} (F : polyGrading k 2 d) (hd : 0 < d) (hF : (F : MvPolynomial (Fin 3) k) ≠ 0) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let I := OrdinaryCentres.finiteIdeal S (OrdinaryCentres.closed_finset S hp)
    let b := blowUpToBase I
    ∃ a : MMP.Mori.PrimeDivisor P →₀ ℕ, a ≠ 0 ∧
      planeEquationIdeal k F = a.prod (fun C n => C.idealSheaf^n) ∧
      let W := inverseTransformDivisor b (a.sum fun C n => Finsupp.single C (n : ℤ))
      ∃ T : MMP.Mori.PrimeDivisor P → MMP.Mori.PrimeDivisor (blowUp I),
        (∀ C, inverseTransformPrimeDivisor b C = some (T C)) ∧
        W = a.sum (fun C n => Finsupp.single (T C) (n : ℤ)) ∧
        (∀ C, W (T C) = (a C : ℤ)) ∧ 0 ≤ W ∧ W ≠ 0 := by
  obtain ⟨a, ha, he, _, _⟩ := exists_planeEquation_components k F hd hF
  exact ⟨a, ha, he, effective_inverseTransform_prime_weights _
    (finiteBlowup_has_primeTransform (projToSpecCoeff k 2)
      (polynomialPlane_isSmoothProjectiveIntegralSurface k) S hp) a ha⟩


/-- On a degree-one plane chart the stalk test used for incidence is exactly
membership of the germ of F/f^d in the corresponding power of the maximal ideal. -/
theorem planeEquation_stalk_le_pow_iff_chartFraction {k : Type u} [Field k] {d : ℕ}
    (F : polyGrading k 2 d) (f : polyGrading k 2 1)
    (p : AlgebraicGeometry.Proj (polyGrading k 2))
    (hp : p ∈ AlgebraicGeometry.Proj.basicOpen (polyGrading k 2) (f : MvPolynomial (Fin 3) k)) (t : ℕ) :
    let P := AlgebraicGeometry.Proj (polyGrading k 2)
    let U := AlgebraicGeometry.Proj.basicOpen (polyGrading k 2) (f : MvPolynomial (Fin 3) k)
    let b : polyGrading k 2 (d • (1 : ℕ)) := ⟨(F : MvPolynomial (Fin 3) k), by simpa using F.2⟩
    (planeEquationIdeal k F).stalkIdeal p ≤ IsLocalRing.maximalIdeal (P.presheaf.stalk p)^t ↔
      (P.presheaf.germ U p hp).hom (AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction
        (polyGrading k 2) f.2 d b) ∈ IsLocalRing.maximalIdeal (P.presheaf.stalk p)^t := by
  let G := polyGrading k 2
  let P := AlgebraicGeometry.Proj G
  let U : P.affineOpens := ⟨AlgebraicGeometry.Proj.basicOpen G (f : MvPolynomial (Fin 3) k),
    AlgebraicGeometry.Proj.isAffineOpen_basicOpen G _ f.2 Nat.one_pos⟩
  letI := Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertibleModule_twistingSheaf
    G (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading k 2) (d : ℤ)
  have hc := AlgebraicGeometry.ProjectiveSpectrum.Proj.zeroScheme_degreeSection_ideal_basicOpen_of_degree_eq
    G f.2 Nat.one_pos d (m := d) (by simp) F (by simpa using F.2)
  have hs := IdealSheafData.stalk_eq_span_germ_of_ideal_eq_span (I := planeEquationIdeal k F)
    (U := U) hp hc
  dsimp only
  rw [Scheme.IdealSheafData.stalkIdeal_eq_stalk, hs, Ideal.span_singleton_le_iff_mem]

end DelPezzo.BlowupCriterion
