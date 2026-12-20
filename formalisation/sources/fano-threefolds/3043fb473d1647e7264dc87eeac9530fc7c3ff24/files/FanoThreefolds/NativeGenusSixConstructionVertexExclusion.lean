import FanoThreefolds.NativeGenusSixConstructionResidual
import FanoThreefolds.NativeGenusSixConstructionVertexEquations
import FanoThreefolds.NativeGenusSixConstructionVertexQuadric
import FanoThreefolds.NativeGenusSixConstructionVertexRings
import StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.Basic
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

open AlgebraicGeometry CategoryTheory IsLocalRing
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix

private theorem dimension_drop_of_generating_stalk {P : Scheme.{u}} [IsLocallyNoetherian P]
    (I : P.IdealSheafData) (z : I.subscheme) {n : ℕ}
    (a : Fin n → P.presheaf.stalk (I.subschemeι z))
    (generators : AlgebraicGeometry.IdealSheafData.stalk I (I.subschemeι z) =
      Ideal.span (Set.range a)) :
    ringKrullDim (P.presheaf.stalk (I.subschemeι z)) ≤
      ringKrullDim (I.subscheme.presheaf.stalk z) + n := by
  apply localDimension_le_quotient_add_generators (I.subschemeι.stalkMap z).hom
    (I.subschemeι.stalkMap_surjective z) a
  rw [← AlgebraicGeometry.IdealSheafData.stalk_ker_of_isClosedImmersion I.subschemeι z,
    Scheme.IdealSheafData.ker_subschemeι]
  exact generators

private theorem dimension_drop_on_quadric {k : Type u} [Field k]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    [IsLocallyNoetherian (linearIdeal L).subscheme] (y : (quadricIdeal L Q).subscheme) :
    ringKrullDim ((linearIdeal L).subscheme.presheaf.stalk ((quadricIdeal L Q).subschemeι y)) ≤
      ringKrullDim ((quadricIdeal L Q).subscheme.presheaf.stalk y) + 1 := by
  obtain ⟨g, principal⟩ := planeQuadric_stalk_principal L Q y
  let a : Fin 1 → (linearIdeal L).subscheme.presheaf.stalk ((quadricIdeal L Q).subschemeι y) :=
    fun _ => g
  have rangeA : Set.range a = {g} := Set.range_const
  apply localDimension_le_quotient_add_generators ((quadricIdeal L Q).subschemeι.stalkMap y).hom
    ((quadricIdeal L Q).subschemeι.stalkMap_surjective y) a
  rw [rangeA]
  exact principal

private theorem square_under_stalk {P Y : Scheme.{u}} (d : Y ⟶ P) (y : Y)
    (I : P.IdealSheafData)
    (order : AlgebraicGeometry.IdealSheafData.stalk I (d y) ≤
      maximalIdeal (P.presheaf.stalk (d y)) ^ 2) :
    (AlgebraicGeometry.IdealSheafData.stalk I (d y)).map (d.stalkMap y).hom ≤
      maximalIdeal (Y.presheaf.stalk y) ^ 2 := by
  calc
    _ ≤ Ideal.map (d.stalkMap y).hom (maximalIdeal (P.presheaf.stalk (d y)) ^ 2) :=
      Ideal.map_mono order
    _ ≤ _ := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le (d.stalkMap y).hom) 2

/-- A smooth supplied threefold with the frozen intersection ideal avoids the
projective vertex. This holds for an arbitrary section of the restricted O(2)
on the plane, in both positions of the plane relative to the vertex. -/
theorem vertex_not_in_range {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → polyGrading k 10 1) (Q : QuadraticSection L)
    (image : j.ker = sectionIdeal L Q) (dimX : topologicalKrullDim X ≤ 3) :
    Vertex.point k ∉ Set.range j := by
  rintro ⟨x, atVertex⟩
  let P := Vertex.ambient k
  let V := linearIdeal L
  let Y := quadricIdeal L Q
  let d : Y.subscheme ⟶ P := Y.subschemeι ≫ V.subschemeι
  obtain ⟨h, triangle, closed, _, stalk⟩ := exists_planeQuadric_factor_with_cone_stalk j L Q image
  letI : IsClosedImmersion h := closed
  let y : Y.subscheme := h x
  let z : V.subscheme := Y.subschemeι y
  have pointEq : V.subschemeι z = Vertex.point k :=
    (congrArg (fun m : X ⟶ P => m x) triangle).trans atVertex
  letI : IsProper (projToSpecCoeff k 10) :=
    Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff k 10
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (projToSpecCoeff k 10)
  letI : IsLocallyNoetherian V.subscheme := LocallyOfFiniteType.isLocallyNoetherian V.subschemeι
  letI : IsLocallyNoetherian Y.subscheme := LocallyOfFiniteType.isLocallyNoetherian Y.subschemeι
  letI : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth_over_field s x
  have pointDim : ringKrullDim (P.presheaf.stalk (V.subschemeι z)) = 10 :=
    (congrArg (fun t : P => ringKrullDim (P.presheaf.stalk t)) pointEq).trans
      (Vertex.point_stalk_dimension k)
  obtain ⟨a, generators⟩ := Vertex.linear_stalk_generated k L (V.subschemeι z) pointEq
  have plane := dimension_drop_of_generating_stalk V z a generators
  have quadric := dimension_drop_on_quadric L Q y
  have order : RingHom.ker (h.stalkMap x).hom ≤ maximalIdeal (Y.subscheme.presheaf.stalk y) ^ 2 :=
    (stalk x).le.trans (square_under_stalk d y (coneIdeal k) (Vertex.cone_stalk_le_square k (d y) pointEq))
  have residual := localDimension_le_regular_of_square_kernel (h.stalkMap x).hom
    (h.stalkMap_surjective x) order
  have small : ringKrullDim (X.presheaf.stalk x) ≤ 3 :=
    (le_iSup (fun t : X => ringKrullDim (X.presheaf.stalk t)) x).trans
      ((topologicalKrullDim_eq_iSup_krullDimOfRing_stalk X).symm.le.trans dimX)
  have quadricBound : ringKrullDim (V.subscheme.presheaf.stalk z) ≤ (3 : WithBot ℕ∞) + 1 :=
    quadric.trans (add_le_add (residual.trans small) (le_refl 1))
  have impossible : (10 : WithBot ℕ∞) ≤ (3 + 1) + 3 :=
    pointDim.symm.le.trans (plane.trans (add_le_add quadricBound (le_refl 3)))
  norm_num at impossible

end FanoThreefolds.PanelE.GenusSix
