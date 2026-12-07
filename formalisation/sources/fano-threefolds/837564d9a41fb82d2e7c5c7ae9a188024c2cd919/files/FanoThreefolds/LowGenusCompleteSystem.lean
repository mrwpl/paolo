import FanoThreefolds.LowGenusTargets
import FanoThreefolds.PanelEResidualSingleTieAnticanonicalMap
import FanoThreefolds.PanelEGenusThreeImage

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE.LowGenus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Scheme.{u}}
  (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s] (dim : topologicalKrullDim X = 3)

/-- The image degree is the degree of the extension of actual function fields. -/
def DoubleMapToImage {m : ℕ} (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m)) : Prop :=
  ∃ (_ : IsIntegral X) (_ : IsIntegral j.ker.subscheme) (p : X ⟶ j.ker.subscheme)
    (_ : IsFinite p) (_ : IsDominant p), p ≫ j.ker.subschemeι = j ∧
      Function.Surjective p ∧ degreeOver p = 2

/-- Specialize the unrestricted complete morphism to the original polynomial ambient space.
The same morphism carries the polarization, completeness and degree alternative. -/
theorem fixedAmbientMap (m : ℕ) {d : ℤ} (v : AtVolume s dim d) (h : d = 2*(m : ℤ)-4) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k m),
      IsFinite j ∧ CompletePolarization s j ∧ (IsClosedImmersion j ∨ DoubleMapToImage j) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨ample,rho,idx,vol⟩ := v
  have numbers := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  obtain ⟨n,j,rank,fin,tri,polar,complete,alt⟩ :=
    anticanonicalMapStatement_proved k X s dim ample rho idx
  change Module.finrank k (globalSectionsOverField k s A) = n+1 at rank
  change selfIntersectionNumber k s (𝟙 X) 3 dim.le A = d at vol
  have mn : n = m := by omega
  subst n
  exact ⟨j,fin,⟨tri,polar,complete⟩,alt⟩

/-- In genus three the closed-immersion branch already has its full quartic ideal.
The remaining double-map conclusion here is just the degree and factorization. -/
theorem quartic_or_doubleMap (v : AtVolume s dim 4) :
    ∃ j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 4), IsFinite j ∧ CompletePolarization s j ∧
      ((IsClosedImmersion j ∧ ∃ F : polyGrading k 4 4, F.val ≠ 0 ∧ j.ker = quarticAuxiliaryIdeal F) ∨
        DoubleMapToImage j) := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  obtain ⟨ample,rho,idx,vol⟩ := v
  have numbers := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl A) ample
  change selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 4 at vol
  have five : Module.finrank k (globalSectionsOverField k s A) = 5 := by omega
  have gen := anticanonicalGlobalGenerationStatement_proved k X s dim ample rho idx
  obtain ⟨j,fin,tri,p,full,alt⟩ := genusThreeCompleteMap_of_generation s dim ample rho idx five gen
  exact ⟨j,fin,⟨tri,p,full⟩,alt⟩

end FanoThreefolds.PanelE.LowGenus
