import FanoThreefolds.NativeGenusSixConstructionExtendedKernel
import FanoThreefolds.NativeGenusSixConstructionPlaneQuadric

open AlgebraicGeometry CategoryTheory
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

variable {k : Type u} [Field k]

/-- The actual plane subscheme of P¹⁰, identified over k with the polynomial
P⁷ via the extended coordinate quotient; every twist is pinned along that map. -/
theorem plane_iso_of_marked_quotient (L : Fin 3 → One k 10)
    (b : Fin 10 → One k 6) (spanning : Submodule.span k (Set.range b) = ⊤)
    (kernel : RingHom.ker (substitution (extendRows b)).toRingHom =
      Ideal.span (Set.range fun i => (L i).val)) :
    ∃ e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme,
      e.hom ≫ (linearIdeal L).subschemeι = embedding (extendRows b) (extendRows_span b spanning) ∧
      e.hom ≫ ((linearIdeal L).subschemeι ≫ projToSpecCoeff k 10) = projToSpecCoeff k 7 ∧
      ∀ n : ℤ, Nonempty ((Scheme.Modules.pullback e.hom).obj
        ((Scheme.Modules.pullback (linearIdeal L).subschemeι).obj (twistingSheaf (polyGrading k 10) n)) ≅
        twistingSheaf (polyGrading k 7) n) := by
  let V := linearIdeal L
  let a := embedding (extendRows b) (extendRows_span b spanning)
  letI : IsClosedImmersion a := inferInstanceAs
    (IsClosedImmersion (embedding (extendRows b) (extendRows_span b spanning)))
  have image : a.ker = V := embedding_kernel (extendRows b) (extendRows_span b spanning) L kernel
  have same : V.subschemeι.ker = a.ker := V.ker_subschemeι.trans image.symm
  let f := IsClosedImmersion.lift V.subschemeι a same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift V.subschemeι a same
  let e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ V.subscheme := asIso f
  have square : e.hom ≫ V.subschemeι = a := IsClosedImmersion.lift_fac V.subschemeι a same.le
  refine ⟨e, square, ?_, fun n => ?_⟩
  · rw [← Category.assoc, square]
    exact embedding_over (extendRows b) (extendRows_span b spanning)
  · let T := twistingSheaf (polyGrading k 10) n
    exact ⟨(Scheme.Modules.pullbackComp e.hom V.subschemeι).app T ≪≫
      (Scheme.Modules.pullbackCongr square).app T ≪≫ twistIso (extendRows b) (extendRows_span b spanning) n⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
