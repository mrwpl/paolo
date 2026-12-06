import FanoThreefolds.PanelEGenusFiveFamilyGeometry
import FanoThreefolds.PanelEGenusFiveModel

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
namespace FanoThreefolds.PanelE.GenusFive.Family
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Ordered triples of quadrics admit a smooth coefficient open containing the
diagonal Vandermonde example. Each of its field fibres is the stated actual
polarized complete intersection. -/
theorem locusStatement_proved : LocusStatement.{u} := by
  refine ⟨coefficient_counts.1,coefficient_counts.2,?_⟩
  intro k _ _ _
  refine ⟨goodOpen k,?_,?_,goodOpen_relativeSmooth k,?_⟩
  · exact ⟨exampleForm k 0, exampleForm k 1, exampleForm k 2,
      exampleEquations k, example_mem_goodOpen k⟩
  · letI : IsProper (familyMap k) := tripleProjection_proper _ _ _
    infer_instance
  · intro K _ _ q r t
    refine ⟨familyFiberComparison k q r t,?_⟩
    intro mem
    have reg := regularTriple_of_mem_goodOpen k q r t mem
    have smooth := smooth_of_mem_goodOpen k q r t mem
    let j := (tripleIdeal q r t).subschemeι
    let s := j ≫ projToSpecCoeff K 6
    letI : Smooth s := smooth
    have ker := Scheme.IdealSheafData.ker_subschemeι (tripleIdeal q r t)
    obtain ⟨variety,int,dim⟩ := modelGeometry j q r t reg ker smooth
    letI : IsProjectiveVariety K s := variety
    letI : IsIntegral (tripleIdeal q r t).subscheme := int
    refine ⟨reg,inferInstance,MMP.Intersection.smoothOfRelativeDimension_of_isVariety s 3 dim,?_⟩
    intro _
    letI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact modelStatement_proved K _ j q r t reg ker smooth

end FanoThreefolds.PanelE.GenusFive.Family
