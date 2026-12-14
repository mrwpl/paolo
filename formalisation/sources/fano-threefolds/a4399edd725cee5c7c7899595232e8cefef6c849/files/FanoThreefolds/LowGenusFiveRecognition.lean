import FanoThreefolds.LowGenusFiveImageCone
import FanoThreefolds.LowGenusFiveEmbeddedRecognition
import FanoThreefolds.LowGenusImageEquations

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The image of a finite degree-two complete anticanonical map in genus
five would admit a nonzero sum-of-two-products quadratic relation on the
original threefold. Its primitive anticanonical class excludes that relation. -/
theorem genusFive_noDoubleImage {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (v : AtVolume s dim 8)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 6)) (comp : CompletePolarization s j) :
    ¬ DoubleMapToImage j := by
  rintro ⟨integralX, integralY, p, finite, dom, factor, _, two⟩
  letI : IsIntegral X := integralX
  letI : IsIntegral j.ker.subscheme := integralY
  letI : IsFinite p := finite
  letI : IsDominant p := dom
  let i := j.ker.subschemeι
  let L := twistingSheaf (polyGrading k 6) 1
  obtain ⟨F, ind, eqs⟩ := genusFiveDoubleImage_sixEquations s dim v j comp p factor two
  obtain ⟨dy,_⟩ := imageDegree s dim v j comp p factor
  have full : Function.Injective (pullbackSectionTop (p ≫ i) L) := by
    rw [show p ≫ i = j from factor]
    exact comp.2.2.1
  have nd : Function.Injective (pullbackSectionTop i L) := by
    intro a b h
    apply full
    apply Scheme.Modules.inv_app_injective ((Scheme.Modules.pullbackComp p i).app L) (op ⊤)
    have middle := congrArg (pullbackSectionTop p ((Scheme.Modules.pullback i).obj L)) h
    exact (pullbackSectionTop_comp p i L a).trans
      (middle.trans (pullbackSectionTop_comp p i L b).symm)
  have ker : i.ker = j.ker := j.ker.ker_subschemeι
  obtain ⟨Q, nz, eq, prod⟩ := QuadricNet.six_quadrics_force_lowRank i dy nd F ind
    (fun a => (eqs a).trans ker.ge)
  exact completeMap_noTwoProducts s dim v j comp Q nz (eq.trans ker.le) prod

/-- The complete original anticanonical model of a genus-five rank-one
index-one smooth Fano threefold is the full regular intersection of three
quadrics in polynomial projective six-space. -/
theorem genusFiveRecognitionStatement_proved : GenusFiveRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ dim v
  obtain ⟨j, _, comp, closed | double⟩ := fixedAmbientMap s dim 6 v (by norm_num)
  · letI : IsClosedImmersion j := closed
    exact genusFive_completeIntersection_of_closedImmersion s dim v j comp
  · exact (genusFive_noDoubleImage s dim v j comp double).elim

end FanoThreefolds.PanelE.LowGenus
