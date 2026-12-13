import FanoThreefolds.NativeGenusSixConstructionIntersection
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.UFDExtension

open AlgebraicGeometry CategoryTheory
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)

universe u

namespace FanoThreefolds.PanelE.GenusSix

/-- Intersecting a closed immersion with an ambient ideal induces precisely the
inverse-image ideal on the intermediate scheme, including on its local rings. -/
theorem exists_factor_with_residual_stalk {P T X : Scheme.{u}}
    (d : T ⟶ P) [IsClosedImmersion d] (C : P.IdealSheafData)
    (j : X ⟶ P) [IsClosedImmersion j] (image : j.ker = C ⊔ d.ker) :
    ∃ h : X ⟶ T, h ≫ d = j ∧ IsClosedImmersion h ∧ h.ker = C.comap d ∧
      ∀ x : X, RingHom.ker (h.stalkMap x).hom =
        (AlgebraicGeometry.IdealSheafData.stalk C (d (h x))).map (d.stalkMap (h x)).hom := by
  have inc : d.ker ≤ j.ker := by rw [image]; exact le_sup_right
  let h := IsClosedImmersion.lift d j inc
  have triangle : h ≫ d = j := IsClosedImmersion.lift_fac d j inc
  letI : IsClosedImmersion (h ≫ d) := by rw [triangle]; infer_instance
  letI : IsClosedImmersion h := IsClosedImmersion.of_comp_isClosedImmersion h d
  have own : d.ker.comap d = ⊥ := by
    refine le_antisymm ?_ bot_le
    simpa only [Scheme.IdealSheafData.map_bot] using
      Scheme.IdealSheafData.comap_map_le (⊥ : T.IdealSheafData) d
  have residual : h.ker = C.comap d := by
    rw [← AlgebraicGeometry.ker_comap_of_factorization j d h triangle, image,
      Scheme.IdealSheafData.comap_sup, own, sup_bot_eq]
  refine ⟨h, triangle, inferInstance, residual, fun x => ?_⟩
  rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion h x, residual]
  exact AlgebraicGeometry.stalk_comap C d (h x)

/-- On the actual quadric in the supplied plane, the remaining ideal is the
restriction of the five Plücker equations on the projective cone. -/
theorem exists_planeQuadric_factor_with_cone_stalk {k : Type u} [Field k] {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (image : j.ker = sectionIdeal L Q) :
    let d := (quadricIdeal L Q).subschemeι ≫ (linearIdeal L).subschemeι
    ∃ h : X ⟶ (quadricIdeal L Q).subscheme, h ≫ d = j ∧ IsClosedImmersion h ∧
      h.ker = (coneIdeal k).comap d ∧
      ∀ x : X, RingHom.ker (h.stalkMap x).hom =
        (AlgebraicGeometry.IdealSheafData.stalk (coneIdeal k) (d (h x))).map
          (d.stalkMap (h x)).hom := by
  let d := (quadricIdeal L Q).subschemeι ≫ (linearIdeal L).subschemeι
  letI : IsClosedImmersion d := inferInstanceAs
    (IsClosedImmersion ((quadricIdeal L Q).subschemeι ≫ (linearIdeal L).subschemeι))
  exact exists_factor_with_residual_stalk d (coneIdeal k) j image

end FanoThreefolds.PanelE.GenusSix
