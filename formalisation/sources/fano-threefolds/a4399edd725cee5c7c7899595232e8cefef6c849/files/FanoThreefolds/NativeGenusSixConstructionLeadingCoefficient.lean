import FanoThreefolds.NativeGenusSixConstructionMarkedPoint
import FanoThreefolds.NativeGenusSixConstructionRelativePolynomial
import FanoThreefolds.NativeGenusSixConstructionVertexCoefficient
import FanoThreefolds.NativeGenusSixConstructionVertexValue
import StacksFrontier.AlgebraicGeometry.Constructions.ProjDegreeOneRepresents
import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus

open AlgebraicGeometry CategoryTheory MvPolynomial IsLocalRing
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf degreeSection)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Coordinates

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

private theorem quadric_support_of_mem (F : polyGrading k 7 2)
    (x : AlgebraicGeometry.Proj (polyGrading k 7)) (hx : F.val ∈ x.asHomogeneousIdeal.toIdeal) :
    x ∈ (PanelG.RegularCut.equationIdeal F).support := by
  classical
  let G := polyGrading k 7
  let P := AlgebraicGeometry.Proj G
  let L : P.Modules := twistingSheaf G (2 : ℤ)
  letI invL : Stacks.Ample.IsInvertibleModule P L := PanelG.RegularCut.cutBaseInvertible k 7 2
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible P.sheaf.obj P.ringCatSheaf.property L :=
    @FanoThreefolds.recognitionDivisorInvertible P L invL
  have opens : Stacks.Ample.nonvanishingLocus (X := P) L (degreeSection G 2 F) =
      (Proj.basicOpen G F.val : Set P) :=
    Stacks.AlgebraicGeometry.ProjDegreeOneRepresents.nonvanishingLocus_degreeSection_eq_basicOpen
      G (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 8) k) (d := 1) Nat.one_pos 2 F
  by_contra outside
  change x ∉ (AlgebraicGeometry.zeroScheme P L (degreeSection G 2 F)).supportSet at outside
  have unit := (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme
    (X := P) L (degreeSection G 2 F) x).mpr outside
  rw [opens] at unit
  exact unit hx

/-- Every homogeneous equation realizing the supplied relative quadric in the
marked plane coordinates has a nonzero coefficient on the square of X₀. -/
theorem pure_vertex_coefficient_ne_zero {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L)
    (image : j.ker = sectionIdeal L Q) (dimX : topologicalKrullDim X ≤ 3)
    (inPlane : Vertex.point k ∈ (linearIdeal L).support)
    (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
    (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
    (triangle : e.hom ≫ (linearIdeal L).subschemeι = embedding (extendRows b) (extendRows_span b hb))
    (F : polyGrading k 7 2) (cut : (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F) :
    F.val.coeff (Finsupp.single 0 2) ≠ 0 := by
  obtain ⟨v, lift, nonzero⟩ := exists_planeVertex_with_nonzero_quadric s j L Q image dimX inPlane
  let w := v ≫ e.inv
  have forward : w ≫ e.hom = v := by simp only [w, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have moved : w ≫ embedding (extendRows b) (extendRows_span b hb) = Vertex.rationalPoint k := by
    calc
      _ = w ≫ (e.hom ≫ (linearIdeal L).subschemeι) := congrArg (fun f => w ≫ f) triangle.symm
      _ = (w ≫ e.hom) ≫ (linearIdeal L).subschemeι := (Category.assoc _ _ _).symm
      _ = v ≫ (linearIdeal L).subschemeι := congrArg (fun f => f ≫ (linearIdeal L).subschemeι) forward
      _ = _ := lift
  let x := w (closedPoint k)
  have atVertex : embedding (extendRows b) (extendRows_span b hb) x = Vertex.point k :=
    (congrArg (fun f : Spec (.of k) ⟶ Vertex.ambient k => f (closedPoint k)) moved).trans
      (Vertex.rationalPoint_closedPoint k)
  have directions := (coordinates_of_vertex_preimage b hb x atVertex).2
  have inclusion : Ideal.span ((MvPolynomial.X : Fin 8 → MvPolynomial (Fin 8) k) ''
      Set.range (Fin.succ : Fin 7 → Fin 8)) ≤ x.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact directions i
  intro zero
  have onQuadric := quadric_support_of_mem F x (inclusion
    (mem_direction_ideal_of_pure_coefficient_zero F.val F.property zero))
  rw [← cut, Scheme.IdealSheafData.support_comap] at onQuadric
  change e.hom (w (closedPoint k)) ∈ (quadricIdeal L Q).support at onQuadric
  have value : e.hom (w (closedPoint k)) = v (closedPoint k) :=
    congrArg (fun g : Spec (.of k) ⟶ (linearIdeal L).subscheme => g (closedPoint k)) forward
  rw [value] at onQuadric
  let M := RelativeQuadric.line (linearIdeal L).subschemeι
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible (linearIdeal L).subscheme.sheaf.obj
      (linearIdeal L).subscheme.ringCatSheaf.property M :=
    RelativeQuadric.lineInvertible (linearIdeal L).subschemeι
  apply nonzero
  apply (AlgebraicGeometry.pullbackSection_eq_zero_iff_factorsThrough_zeroScheme
    (linearIdeal L).subscheme M Q v).mpr
  exact (Scheme.IdealSheafData.exists_lift_subschemeι_iff_mem_support (quadricIdeal L Q) v).mpr onQuadric

/-- The chosen coordinates, over-field triangle, transported section and closed
quadric are all the original ones, with the leading square coefficient nonzero. -/
theorem exists_special_plane_quadric_with_nonzero_leading_coefficient
    {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [Smooth s]
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion j]
    (L : Fin 3 → One k 10) (Q : QuadraticSection L) (ind : LinearIndependent k L)
    (image : j.ker = sectionIdeal L Q) (dimX : topologicalKrullDim X ≤ 3)
    (inPlane : Vertex.point k ∈ (linearIdeal L).support) :
    ∃ (b : Fin 10 → One k 6) (hb : Submodule.span k (Set.range b) = ⊤)
      (e : AlgebraicGeometry.Proj (polyGrading k 7) ≅ (linearIdeal L).subscheme)
      (a : (Scheme.Modules.pullback e.hom).obj (RelativeQuadric.line (linearIdeal L).subschemeι) ≅
        twistingSheaf (polyGrading k 7) (2 : ℤ)) (F : polyGrading k 7 2),
      e.hom ≫ (linearIdeal L).subschemeι = embedding (extendRows b) (extendRows_span b hb) ∧
      e.hom ≫ ((linearIdeal L).subschemeι ≫ projToSpecCoeff k 10) = projToSpecCoeff k 7 ∧
      degreeSection (polyGrading k 7) 2 F = Scheme.Modules.Hom.app a.hom ⊤
        (pullbackGlobalSections e.hom (RelativeQuadric.line (linearIdeal L).subschemeι) Q) ∧
      (quadricIdeal L Q).comap e.hom = PanelG.RegularCut.equationIdeal F ∧
      F.val.coeff (Finsupp.single 0 2) ≠ 0 := by
  obtain ⟨b, hb, e, a, F, triangle, base, sectionEq, cut⟩ :=
    exists_special_plane_quadric_coordinates L Q ind inPlane
  exact ⟨b, hb, e, a, F, triangle, base, sectionEq, cut,
    pure_vertex_coefficient_ne_zero s j L Q image dimX inPlane b hb e triangle F cut⟩

end FanoThreefolds.PanelE.GenusSix.Coordinates
