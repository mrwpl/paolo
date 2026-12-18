import FanoThreefolds.NativeGenusNineRecognitionBigCell
import FanoThreefolds.NativeGenusNineRecognitionTangentSections
import FanoThreefolds.NativeGenusNineConstructionAmbientIntegral
import FanoThreefolds.NativeGenusBoundConicScheme

open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelB.LinearSection (One embedding restrictForm equation_comap)
open FanoThreefolds.PanelG.RegularCut (equationIdeal)

universe u
namespace FanoThreefolds.PanelE.GenusNineRecognition
open GenusNine (lagrangianIdeal)
open GenusNine.Transversal
open GenusNine.Adjacent (mask)
open Sym

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}} {d : ℕ}

private theorem graph_substitution (k : Type u) [Field k] :
    (onCell k).toRingHom = (GenusNine.Transversal.substitution k (mask false)).comp
      (dehomCoeff k (chartIndex (mask false))) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change onCell k (C c) = GenusNine.Transversal.substitution k (mask false)
      (dehomCoeff k (chartIndex (mask false)) (C c))
    rw [onCell,aeval_C,MvPolynomial.algebraMap_eq,dehomCoeff_eq_aeval,aeval_C,MvPolynomial.algebraMap_eq,
      GenusNine.Transversal.substitution_C]
  · intro i
    exact (aeval_X (graphValues (mask false) (MvPolynomial.X (R := k))) i).trans
      (substitution_dehom_X k (mask false) i).symm

/-- The chart tested here is that of the literal Grassmannian kernel
pulled back to primitive Plücker coordinates. -/
theorem equation_on_cell [CharZero k] (F : polyGrading k 13 d) :
    equationIdeal F ≤ lagrangianIdeal k ↔ onCell k F.val = 0 := by
  let G := lagrangianIdeal k
  let m := mask false
  let a := chartIndex m
  letI : IsIntegral G.subscheme := ambient_integral k
  obtain ⟨x,hx⟩ := common_point k
  letI : Nonempty (subschemeChart G.subschemeι a) := ⟨⟨x,hx m⟩⟩
  have e := equation_on_chart G.subschemeι a F
  rw [Scheme.IdealSheafData.ker_subschemeι] at e
  refine e.trans ?_
  have eq : onCell k F.val =
      cellRing k m (chartPresentation G.subschemeι a (dehomCoeff k a F.val)) :=
    DFunLike.congr_fun (graph_substitution k) F.val
  rw [eq]
  exact ((cellRing k m).map_eq_zero_iff (x := chartPresentation G.subschemeι a
    (dehomCoeff k a F.val))).symm

theorem quadrics_on_lagrangian [CharZero k] (a : Sym.Index) :
    equationIdeal (Sym.ambient k a) ≤ lagrangianIdeal k :=
  (equation_on_cell _).mpr (ambient_zero k a)

/-- Transfer an arbitrary homogeneous identity, not just one of the
quadrics, to the chosen linear subsystem. -/
theorem equation_on_graph [CharZero k] [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10))
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    (φ : MvPolynomial (Fin 11) k →ₐ[k] R)
    (prime : ∀ n (F : polyGrading k 10 n), φ F.val = 0 ↔
      F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal)
    (z : PForms k) (b l : Six (PForms k)) (w : PForms k)
    (nz : φ z.val ≠ 0)
    (g : Graph (φ z.val) (fun t => φ (b t).val) (fun t => φ (l t).val) (φ w.val))
    (F : polyGrading k 13 d) (van : equationIdeal F ≤ lagrangianIdeal k) :
    equationIdeal (restrictForm (pack z b l w) F) ≤ i.ker := by
  apply GenusBound.Projection.equation_of_generic i d
  apply (prime d _).mp
  change φ (aeval (fun t => (pack z b l w t).val) F.val) = 0
  have h : (fun t => φ (pack z b l w t).val) =
      pack (φ z.val) (fun t => φ (b t).val) (fun t => φ (l t).val) (φ w.val) :=
    pack_map (fun x : PForms k => φ x.val) z b l w
  rw [comp_aeval_apply,h]
  exact g.kills nz F ((equation_on_cell F).mp van)

theorem inside_lagrangian [CharZero k] [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 10)) [IsClosedImmersion i]
    {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    (φ : MvPolynomial (Fin 11) k →ₐ[k] R)
    (prime : ∀ n (F : polyGrading k 10 n), φ F.val = 0 ↔
      F.val ∈ (i (genericPoint Y)).asHomogeneousIdeal)
    (z : PForms k) (b l : Six (PForms k)) (w : PForms k)
    (hb : Submodule.span k (Set.range (pack z b l w)) = ⊤)
    (nz : φ z.val ≠ 0)
    (g : Graph (φ z.val) (fun t => φ (b t).val) (fun t => φ (l t).val) (φ w.val)) :
    lagrangianIdeal k ≤ (i ≫ embedding (pack z b l w) hb).ker := by
  let G := lagrangianIdeal k
  letI : IsIntegral G.subscheme := ambient_integral k
  have lower := GenusBound.Conic.equations_factor G.subschemeι
    (i ≫ embedding (pack z b l w) hb)
  rw [Scheme.IdealSheafData.ker_subschemeι] at lower
  apply lower
  intro a F hF
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
  exact (equation_comap (pack z b l w) hb F).le.trans
    (equation_on_graph i φ prime z b l w nz g F hF)

theorem equations_below [CharZero k] (z : PForms k) (b l : Six (PForms k)) (w : PForms k)
    (hb : Submodule.span k (Set.range (pack z b l w)) = ⊤) (a : Sym.Index) :
    equationIdeal (quadrics z b l w a) ≤
      (lagrangianIdeal k).comap (embedding (pack z b l w) hb) := by
  rw [← restrict_ambient]
  refine (equation_comap (pack z b l w) hb (Sym.ambient k a)).symm.le.trans ?_
  exact (Scheme.IdealSheafData.map_gc _).monotone_l (quadrics_on_lagrangian a)

end FanoThreefolds.PanelE.GenusNineRecognition
