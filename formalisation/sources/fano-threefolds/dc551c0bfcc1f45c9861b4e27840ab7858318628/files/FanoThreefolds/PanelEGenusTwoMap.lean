import FanoThreefolds.PanelEGenusTwoGeneration
import FanoThreefolds.PanelEGenusThreeImage

open AlgebraicGeometry CategoryTheory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u
namespace FanoThreefolds.PanelE

/-- In genus two the original complete anticanonical system gives a finite flat
map of rank two to projective three-space over the supplied field. -/
theorem genusTwoCompleteMap_of_volume_two {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [IsProjectiveVariety k s] [Smooth s]
    (dim : topologicalKrullDim X = 3) :
    let A := sheafDual (canonicalBundle s)
    letI inv : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
    let c := (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ A).2 inv
    Scheme.Modules.IsAmple X A → MMP.Mori.picardNumber s = 1 →
    IsGreatest {n : ℤ | 0 < n ∧ ∃ l : X.picardGroup, X.picardClass A c = n • l} 1 →
    selfIntersectionNumber k s (𝟙 X) 3 dim.le A = 2 →
    Module.finrank k (globalSectionsOverField k s A) = 4 ∧
      Stacks.ProjectiveFromSections.GeneratesStalks (id : Γ(A,⊤) → Γ(A,⊤)) ∧
      ∃ f : X ⟶ AlgebraicGeometry.Proj (polyGrading k 3),
        f ≫ projToSpecCoeff k 3 = s ∧
        Nonempty ((Scheme.Modules.pullback f).obj (twistingSheaf (polyGrading k 3) 1) ≅ A) ∧
        Function.Bijective (pullbackSectionTop f (twistingSheaf (polyGrading k 3) 1)) ∧
        IsFinite f ∧ Flat f ∧ Stacks.Morphisms.IsFiniteLocallyFreeOfRank f 2 := by
  let A := sheafDual (canonicalBundle s)
  letI : Stacks.Ample.IsInvertibleModule X A := PanelG.threefoldAnticanonicalInvertible s dim
  refine fun ample rho idx volume => ?_
  have h := anticanonicalVolume_eq_twice_sections_sub_six s dim A (Iso.refl _) ample
  rw [volume] at h
  have four : Module.finrank k (globalSectionsOverField k s A) = 4 := by omega
  have gen := anticanonicalGlobalGeneration_of_volume_two s dim ample rho idx volume
  exact ⟨four, gen, genusTwoCompleteMap_of_generation s dim A (Iso.refl _) ample four gen⟩

end FanoThreefolds.PanelE
