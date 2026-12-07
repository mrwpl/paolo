import DelPezzo.ContractionProposal
import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MMP.Mori

universe u

namespace DelPezzo

/-- A prime whose generic point is in the isomorphism locus has an actual
prime strict transform. This constructs the prime, rather than assuming
that the Option-valued strict-transform function succeeds. -/
theorem exists_primeTransform_of_mem_biregularLocus {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Surjective f] (P : MMP.Mori.PrimeDivisor Y)
    (hP : P.genericPoint ∈ biregularLocus f) :
    ∃ Q : MMP.Mori.PrimeDivisor X,
      inverseTransformPrimeDivisor f P = some Q ∧ f Q.genericPoint = P.genericPoint := by
  obtain ⟨x, hx⟩ := f.surjective P.genericPoint
  have hxV : f x ∈ biregularLocus f := hx ▸ hP
  have hco : Order.coheight x = 1 := by
    rw [← MMP.Positivity.coheight_map_of_mem_biregularLocus f hxV, hx]
    exact P.coheight_genericPoint
  let Q : MMP.Mori.PrimeDivisor X := AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hco
  have hQ : Q.genericPoint = x := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x hco
  have hmap : f Q.genericPoint = P.genericPoint := hQ ▸ hx
  exact ⟨Q, MMP.Threefold.Resolution.inverseTransformPrimeDivisor_eq_some_of_map_genericPoint
    hmap (hmap ▸ hP), hmap⟩

/-- Every prime target curve, singular or smooth, has a nonexceptional prime
strict transform under the point blowup. -/
theorem exists_primeTransform_blowUp_singleton
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (hY : MMP.Mori.IsVariety k sY)
    (hd : topologicalKrullDim Y = 2) {y : Y} (hy : IsClosed ({y} : Set Y))
    [Surjective (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩))]
    (F : MMP.Mori.PrimeDivisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)))
    (hF : F.idealSheaf = exceptionalIdeal (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩))
    (P : MMP.Mori.PrimeDivisor Y) :
    ∃ Q : MMP.Mori.PrimeDivisor (blowUp (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)),
      inverseTransformPrimeDivisor (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩))
        P = some Q ∧
      blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩) Q.genericPoint = P.genericPoint ∧
      Q ≠ F := by
  have hPne : P.genericPoint ≠ y := by
    intro heq
    have h := P.coheight_genericPoint
    rw [heq, MMP.Threefold.Resolution.coheight_eq_two_of_isClosed hY hd hy] at h
    exact absurd h (by decide)
  obtain ⟨Q, hQ, hmap⟩ := exists_primeTransform_of_mem_biregularLocus
    (blowUpToBase (Scheme.IdealSheafData.vanishingIdeal ⟨{y}, hy⟩)) P
    (MMP.Threefold.Resolution.mem_biregularLocus_blowUpToBase_singleton hy hPne)
  exact ⟨Q, hQ, hmap,
    MMP.Threefold.Resolution.ne_of_inverseTransformPrimeDivisor_blowUp_singleton_eq_some
      hY hd hy hF hQ⟩

/-- For a proper ambient scheme, a prime curve gives the standard ProperCurve
presentation of the very same reduced closed curve. -/
noncomputable def properCurveOfPrime
    {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [MMP.Mori.IsVariety k sX] [IsProper sX] [IsLocallyNoetherian X] [IsNormal X]
    (hd : topologicalKrullDim X = 2)
    (P : MMP.Mori.PrimeDivisor X) : ProperCurve sX := by
  have hP := MMP.Flips.isCurveIn_idealSheaf_of_topologicalKrullDim_eq_two
    (inferInstance : MMP.Mori.IsVariety k sX) hd P
  have hdim : topologicalKrullDim (curveSubschemeAt P.genericPoint) = 1 := by
    change topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure ({P.genericPoint} : Set X))).subscheme = 1
    rw [vanishingIdeal_closure_genericPoint_eq_idealSheaf]
    exact hP.2
  exact ⟨P.genericPoint, isProperCurve_of_isProper sX hdim⟩

@[simp] theorem properCurveOfPrime_point
    {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [MMP.Mori.IsVariety k sX] [IsProper sX] [IsLocallyNoetherian X] [IsNormal X]
    (hd : topologicalKrullDim X = 2)
    (P : MMP.Mori.PrimeDivisor X) : (properCurveOfPrime sX hd P).point = P.genericPoint := rfl

end DelPezzo
