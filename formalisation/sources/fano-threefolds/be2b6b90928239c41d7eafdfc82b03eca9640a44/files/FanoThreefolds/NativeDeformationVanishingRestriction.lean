import FanoThreefolds.NativeDeformationRationalSquare
import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.SheafOfModules (pullbackPicardHom)
universe u
namespace FanoThreefolds.PanelF.Claude20261208

/-- Restriction in the integral Picard group is surjective on the actual residue
square if the structure sheaf on the given fibre has vanishing second cohomology. -/
theorem surjective_picard_of_fibre_H2 {k A : Type u} [Field k] [CommRing A] [IsNoetherianRing A]
    (a : A →+* k) (ha : Function.Surjective a) [(RingHom.ker a).IsMaximal]
    [IsAdicComplete (RingHom.ker a) A] {Y Z : Scheme.{u}}
    (g : Y ⟶ Spec (.of A)) [IsLocallyNoetherian Y] [Flat g] [IsProper g]
    (i : Z ⟶ Y) (z : Z ⟶ Spec (.of k)) (sq : IsPullback i z g (Spec.map (CommRingCat.ofHom a)))
    (h₂ : ∀ c : CategoryTheory.Sheaf.H.{u} ((SheafOfModules.toSheaf Z.ringCatSheaf).obj
      (SheafOfModules.unit Z.ringCatSheaf)) 2, c = 0) :
    Function.Surjective (pullbackPicardHom i) := by
  obtain ⟨hi, hk, hr⟩ := kernel_range_of_rational_square a ha g i z sq
  letI := hi
  exact surjective_picard_closed_immersion i (RingHom.ker a) g hk hr
    (Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso (Stacks.Thickenings.nthOrderZeroIso i) 2 h₂)

end FanoThreefolds.PanelF.Claude20261208
