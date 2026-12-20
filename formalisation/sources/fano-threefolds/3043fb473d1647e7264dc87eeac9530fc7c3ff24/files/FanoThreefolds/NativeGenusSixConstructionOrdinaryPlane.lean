import FanoThreefolds.NativeGenusSixConstructionOrdinaryGraph
import FanoThreefolds.NativeGenusSixConstructionMarkedPoint
import FanoThreefolds.NativeGenusSixConstructionVertexCoefficient
import StacksFrontier.AlgebraicGeometry.Divisors.SplitClosedImmersionIdeal

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open FanoThreefolds.PanelB.LinearSection
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

universe u

namespace FanoThreefolds.PanelE.GenusSix.Ordinary

attribute [local instance] MvPolynomial.gradedAlgebra
variable {k : Type u} [Field k]

/-- A plane missing the actual affine-chart vertex has a row which solves for X₀. -/
theorem exists_pivot_of_vertex_not_mem (L : Fin 3 → One k 10)
    (outside : Vertex.point k ∉ (linearIdeal L).support) :
    ∃ p : Fin 3, Direction.vertexCoefficient (L p) ≠ 0 := by
  classical
  by_contra missing
  apply outside
  change Vertex.point k ∈ (⨆ i, PanelG.RegularCut.equationIdeal (L i)).support
  rw [Scheme.IdealSheafData.support_iSup, Closeds.mem_iInf]
  intro i
  have vanishes : Direction.vertexCoefficient (L i) = 0 := by
    by_contra h
    exact missing ⟨i, h⟩
  let v := Vertex.point k
  have contained : Ideal.span ((MvPolynomial.X : Fin 11 → MvPolynomial (Fin 11) k) ''
      Set.range (Fin.succ : Fin 10 → Fin 11)) ≤ v.asHomogeneousIdeal.toIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact Coordinates.vertex_direction_mem a
  have atVertex : (L i).val ∈ v.asHomogeneousIdeal.toIdeal := contained
    (Coordinates.mem_direction_ideal_of_pure_coefficient_zero (L i).val (L i).property vanishes)
  have support : ((PanelG.RegularCut.equationIdeal (L i)).support : Set (Vertex.ambient k)) =
      ((Proj.basicOpen (polyGrading k 10) (L i).val : Set (Vertex.ambient k)))ᶜ :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.support_zeroScheme_degreeSection_one
      (polyGrading k 10) (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 11) k) (L i)
  exact (Set.ext_iff.mp support v).mpr (fun onOpen => onOpen atVertex)

noncomputable abbrev graph (F : One k 10) :=
  embedding (graphRows (solvedForm F)) (graphRows_span (solvedForm F))

noncomputable abbrev residualRows (L : Fin 3 → One k 10) (p : Fin 3) (i : Fin 2) : One k 9 :=
  linearPart (graphRows (solvedForm (L p))) (L (p.succAbove i))

noncomputable def residualPlane (L : Fin 3 → One k 10) (p : Fin 3) :
    (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData :=
  ⨆ i : Fin 2, PanelG.RegularCut.equationIdeal (residualRows L p i)

theorem graph_ideal (F : One k 10) (hc : Direction.vertexCoefficient F ≠ 0) :
    (graph F).ker = PanelG.RegularCut.equationIdeal F := by
  let b := graphRows (solvedForm F)
  have kernel : RingHom.ker (substitution b).toRingHom =
      Ideal.span (Set.range fun _ : Unit => F.val) := by
    rw [Set.range_const]
    exact graph_polynomial_kernel F hc
  change (embedding b (graphRows_span _)).ker = _
  calc
    _ = PanelB.LinearSection.equationIdeal 10 1 F := by
      simpa only [iSup_const] using embedding_kernel b (graphRows_span _) (fun _ : Unit => F) kernel
    _ = PanelG.RegularCut.equationIdeal F := by
      unfold PanelB.LinearSection.equationIdeal PanelG.RegularCut.equationIdeal
      rfl

/-- The five original cone equations restrict on the solved graph to the five
frozen Plücker equations in the original ten directions. -/
theorem comap_cone_on_graph (g : One k 9) :
    (coneIdeal k).comap (embedding (graphRows g) (graphRows_span g)) = PanelB.pluckerIdeal k := by
  let b := graphRows g
  let a := embedding b (graphRows_span g)
  change (⨆ i, PanelG.RegularCut.equationIdeal (coneQuadric k i)).comap a =
    ⨆ i, PanelB.formIdeal k 2 (PanelB.pluckerQuadrics k i)
  rw [(Scheme.IdealSheafData.map_gc a).l_iSup]
  apply iSup_congr
  intro i
  have form : restrictForm b (coneQuadric k i) = PanelB.pluckerQuadrics k i :=
    Subtype.ext (graph_substitution_directions g (PanelB.pluckerQuadrics k i).val)
  exact (equation_comap b (graphRows_span g) (coneQuadric k i)).trans
    (congrArg (PanelB.formIdeal k 2) form)

theorem comap_plane_on_graph (L : Fin 3 → One k 10) (p : Fin 3)
    (hc : Direction.vertexCoefficient (L p) ≠ 0) :
    (linearIdeal L).comap (graph (L p)) = residualPlane L p := by
  let a := graph (L p)
  let E (i : Fin 3) := PanelG.RegularCut.equationIdeal (L i)
  let R (i : Fin 2) := PanelG.RegularCut.equationIdeal (residualRows L p i)
  have pivot : (E p).comap a ≤ ⊥ := by
    have bound := Scheme.IdealSheafData.comap_map_le
      (⊥ : (AlgebraicGeometry.Proj (polyGrading k 9)).IdealSheafData) a
    rw [Scheme.IdealSheafData.map_bot] at bound
    have same : E p = a.ker := (graph_ideal (L p) hc).symm
    exact (Scheme.IdealSheafData.comap_mono a same.le).trans bound
  have restrict (i : Fin 2) : (E (p.succAbove i)).comap a = R i :=
    equation_comap (graphRows (solvedForm (L p))) (graphRows_span _) (L (p.succAbove i))
  change (⨆ i, E i).comap a = ⨆ i, R i
  rw [(Scheme.IdealSheafData.map_gc a).l_iSup]
  apply le_antisymm
  · apply iSup_le
    intro i
    by_cases eqp : i = p
    · subst i
      exact pivot.trans bot_le
    · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq eqp
      rw [← hr, restrict]
      exact le_iSup R r
  · exact iSup_le fun r => (restrict r).symm.le.trans
      (le_iSup (fun i => (E i).comap a) (p.succAbove r))

/-- Projection from the vertex identifies the supplied plane avoiding it with
the two independent residual hyperplanes in P⁹. Its inverse is the graph of
the solved linear form. Both triangles and the structure map are recorded. -/
theorem exists_ordinary_plane_over (L : Fin 3 → One k 10) (ind : LinearIndependent k L)
    (outside : Vertex.point k ∉ (linearIdeal L).support) :
    ∃ p : Fin 3, Direction.vertexCoefficient (L p) ≠ 0 ∧ LinearIndependent k (residualRows L p) ∧
      ∃ e : (residualPlane L p).subscheme ≅ (linearIdeal L).subscheme,
        e.hom ≫ (linearIdeal L).subschemeι = (residualPlane L p).subschemeι ≫ graph (L p) ∧
        (e.inv ≫ (residualPlane L p).subschemeι) ≫ graph (L p) = (linearIdeal L).subschemeι ∧
        e.hom ≫ ((linearIdeal L).subschemeι ≫ projToSpecCoeff k 10) =
          (residualPlane L p).subschemeι ≫ projToSpecCoeff k 9 := by
  obtain ⟨p, hc⟩ := exists_pivot_of_vertex_not_mem L outside
  let I := linearIdeal L
  let D := residualPlane L p
  let a := graph (L p)
  letI : IsClosedImmersion a := inferInstanceAs
    (IsClosedImmersion (embedding (graphRows (solvedForm (L p))) (graphRows_span _)))
  have contained : a.ker ≤ I := (graph_ideal (L p) hc).le.trans
    (le_iSup (fun i => PanelG.RegularCut.equationIdeal (L i)) p)
  have pushed : D.map a = I := calc
    _ = (I.comap a).map a := congrArg (fun J => Scheme.IdealSheafData.map J a)
      (comap_plane_on_graph L p hc).symm
    _ = I ⊔ a.ker := Stacks.IdealSheaf.map_comap_of_isClosedImmersion a I
    _ = I := sup_eq_left.mpr contained
  let m := D.subschemeι ≫ a
  letI : IsClosedImmersion m := inferInstanceAs (IsClosedImmersion (D.subschemeι ≫ a))
  have same : I.subschemeι.ker = m.ker := I.ker_subschemeι.trans pushed.symm
  let f := IsClosedImmersion.lift I.subschemeι m same.le
  letI : IsIso f := IsClosedImmersion.isIso_lift I.subschemeι m same
  let e : D.subscheme ≅ I.subscheme := asIso f
  have triangle : e.hom ≫ I.subschemeι = D.subschemeι ≫ a :=
    IsClosedImmersion.lift_fac I.subschemeι m same.le
  refine ⟨p, hc, residual_rows_independent L ind p hc, e, triangle, ?_, ?_⟩
  · calc
      _ = e.inv ≫ (D.subschemeι ≫ a) := Category.assoc _ _ _
      _ = e.inv ≫ (e.hom ≫ I.subschemeι) := congrArg (fun f => e.inv ≫ f) triangle.symm
      _ = I.subschemeι := e.inv_hom_id_assoc I.subschemeι
  · calc
      _ = (e.hom ≫ I.subschemeι) ≫ projToSpecCoeff k 10 := (Category.assoc _ _ _).symm
      _ = (D.subschemeι ≫ a) ≫ projToSpecCoeff k 10 := congrArg (fun f => f ≫ projToSpecCoeff k 10) triangle
      _ = D.subschemeι ≫ (a ≫ projToSpecCoeff k 10) := Category.assoc _ _ _
      _ = _ := congrArg (fun f => D.subschemeι ≫ f)
        (embedding_over (graphRows (solvedForm (L p))) (graphRows_span _))

end FanoThreefolds.PanelE.GenusSix.Ordinary
