import FanoThreefolds.PanelBPluckerComparison

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u
namespace FanoThreefolds.PanelB

/-- The actual inverse image of three linear hyperplanes on the native rank-two
quotient Grassmannian. The inverse-image ideal retains its scheme structure. -/
noncomputable def nativeSectionIdeal (k : Type u) [Field k] (L : Fin 3 → polyGrading k 9 1) :
    (Grassmannian.schemeOverRing 3 5 (.of k)).IdealSheafData :=
  (⨆ i : Fin 3, formIdeal k 1 (L i)).comap (Plucker.immersion k)

/-- Composing the given native section with the Plücker immersion retains its entire scheme ideal. -/
theorem nativeSection_imageIdeal (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Grassmannian.schemeOverRing 3 5 (.of k)) [IsClosedImmersion f]
    (L : Fin 3 → polyGrading k 9 1) (h : f.ker = nativeSectionIdeal k L) :
    (f ≫ Plucker.immersion k).ker = linearSectionIdeal k L := by
  rw [Scheme.Hom.ker_comp, h]
  change ((⨆ t : Fin 3, formIdeal k 1 (L t)).comap (Plucker.immersion k)).map
    (Plucker.immersion k) = linearSectionIdeal k L
  rw [Stacks.IdealSheaf.map_comap_of_isClosedImmersion, pluckerImmersion_kernel]
  exact sup_comm _ _

end FanoThreefolds.PanelB
