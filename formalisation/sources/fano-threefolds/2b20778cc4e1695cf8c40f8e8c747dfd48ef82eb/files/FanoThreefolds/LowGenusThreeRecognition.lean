import FanoThreefolds.LowGenusCompleteSystem
import FanoThreefolds.LowGenusThreeQuadricSmooth
import FanoThreefolds.LowGenusThreeOddLine
import FanoThreefolds.LowGenusThreeCoverAlgebra
import FanoThreefolds.LowGenusThreeBranch

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u
attribute [local instance] MvPolynomial.gradedAlgebra

namespace FanoThreefolds.PanelE.LowGenus

/-- The degree-two branch of the intrinsic complete map is the actual cyclic cover of its
smooth image quadric, with a nonzero smooth quartic branch section on that image. -/
theorem doubleQuadricImage_of_completeMap {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) (v : AtVolume s dim 4)
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4))
    (c : CompletePolarization s j) (cover : DoubleMapToImage j) : DoubleQuadricImage j := by
  obtain ⟨intX,intQ,π,finite,dominant,factor,surj,two⟩ := cover
  letI : IsIntegral X := intX
  letI : IsIntegral j.ker.subscheme := intQ
  letI : IsFinite π := finite
  letI : IsDominant π := dominant
  let i := j.ker.subschemeι
  let q := i ≫ projToSpecCoeff k 4
  letI : IsClosedImmersion i := IsClosedImmersion.instSubschemeι _
  obtain ⟨F,nz,ker⟩ := degreeTwoQuadricEquation s dim v j c π factor two
  have sq : Smooth q := completeQuadricImage_smooth s dim v j c F nz ker
  letI : Smooth q := sq
  letI : IsNormal j.ker.subscheme := isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  have dy := (topologicalKrullDim_eq_of_isFinite_of_isDominant π).symm.trans dim
  obtain ⟨flat,rank⟩ := degreeTwoFlatRank s q π two
  letI : Stacks.Morphisms.IsFiniteLocallyFreeOfRank π 2 := rank
  obtain ⟨base,⟨polar⟩,_⟩ := c
  have triangle : π ≫ q = s := by
    change π ≫ i ≫ projToSpecCoeff k 4 = s
    rw [← Category.assoc, factor, base]
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  let T := twistingSheaf (polyGrading k 4) 1
  let pol : doubleQuadricTwist i π 1 ≅ A :=
    (Scheme.Modules.pullbackComp π i).app T ≪≫ (Scheme.Modules.pullbackCongr factor).app T ≪≫ polar
  have cube : selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 := v.2.2.2
  have numbers := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) v.1
  have five : Module.finrank k (globalSectionsOverField k s A) = 5 := by omega
  let τ := doubleCoverTrace q π
  have oddLine := traceKernelIsoMinusTwo i F nz (j.ker.ker_subschemeι.trans ker) dy π s dim
    triangle A (Iso.refl A) v.1 pol five rank τ (doubleCoverTrace_retracts q π)
  obtain ⟨b,hb,algebra⟩ := FanoThreefolds.LowGenus.quarticBranchAlgebraOfKernel i π oddLine
  have hs : Smooth (π ≫ q) := triangle.symm ▸ inferInstanceAs (Smooth s)
  have branch := FanoThreefolds.LowGenus.quarticBranchSmoothOfSuppliedCover i π b hb algebra hs
  exact ⟨F,nz,ker,sq,intX,intQ,π,finite,dominant,factor,surj,two,flat,b,hb,branch,algebra,
    doubleQuadricIso i b π algebra⟩

/-- Intrinsic genus-three recognition over the original field using the complete
anticanonical system, in both the quartic and the double-quadric cases. -/
theorem genusThreeRecognitionStatement_proved : GenusThreeRecognitionStatement.{u} := by
  intro k _ _ _ X s _ _ dim v
  obtain ⟨j,finite,complete,closed | doubleMap⟩ := quartic_or_doubleMap s dim v
  · exact ⟨j,finite,complete,Or.inl closed⟩
  · exact ⟨j,finite,complete,Or.inr (doubleQuadricImage_of_completeMap s dim v j complete doubleMap)⟩

end FanoThreefolds.PanelE.LowGenus
