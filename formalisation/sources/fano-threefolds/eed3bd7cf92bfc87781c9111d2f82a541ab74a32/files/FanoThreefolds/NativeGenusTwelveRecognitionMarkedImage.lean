import FanoThreefolds.NativeGenusTwelveRecognitionMarkedJacobian
import FanoThreefolds.NativeGenusTwelveRecognitionContainment
import FanoThreefolds.NativeGenusTwelveConstructionFamilySmooth
import FanoThreefolds.NativeGenusSevenConstructionAffineGenericPoint

/-! The smooth part of the actual isotropic locus meets the given
threefold. The normalized marking evaluates to the initial coordinate
plane and detects a nonvanishing pullback of a Jacobian minor. -/

open AlgebraicGeometry CategoryTheory MvPolynomial TopologicalSpace
open Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open FanoThreefolds.PanelE.Claude20261209.GenusEight.RChart (jacobian)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
open GenusTwelve (orderedDimension Column position ChartVars equations substitution)
open GenusTwelve.Family (total embed project minorOpen chartEquiv smooth_minor)
open PanelG.RegularCut (equationIdeal)
open PanelB.LinearSection (One embedding restrictForm equation_comap)
open GenusBound.GenericLine GenusBound.Projection LowGenus
attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y : Scheme.{u}}

def ThroughInitial (j : Y ⟶ GenusTwelve.Plane k) : Prop :=
  ∀ d : ℕ, ∀ F : polyGrading k orderedDimension d, equationIdeal F ≤ j.ker →
    aeval (values (Net.graph (1 : k) 0)) F.val = 0

def RegularInitial (B : GenusTwelve.Net k) : Prop :=
  ∃ e : Fin 9 ↪ ChartVars.{u} initial,
    (Matrix.of fun a b : Fin 9 => eval 0 (pderiv (e a) (equations B initial b))).det ≠ 0

private theorem mark_graph {R : Type v} [CommRing R] [Algebra k R]
    (ρ : R →ₐ[k] k) (w : R) (x : Fin 3 → Fin 4 → R)
    (ew : ρ w = 1) (ex : ∀ i j, ρ (x i j) = 0)
    (v : Fin (orderedDimension+1) → R)
    (read : ∀ q : Column, w^2 * v (position q) = Grassmannian.plucker (Net.graph w x) q) :
    (fun t => ρ (v t)) = values (Net.graph (1 : k) 0) := by
  have zero : (Net.graph w x).map ρ.toRingHom = Net.graph (1 : k) 0 := by
    ext i j
    change ρ (Net.graph w x i j) = _
    refine Fin.addCases (m := 3) (n := 4) (fun d => ?_) (fun d => ?_) j <;>
      simp [Net.graph,ex,ew,apply_ite ρ]
  funext t
  obtain ⟨q,rfl⟩ := (Grassmannian.pluckerIndexEquiv 4 7).surjective t
  have eq := congrArg ρ (read q)
  rw [map_mul,map_pow,ew,one_pow,one_mul] at eq
  exact eq.trans ((Grassmannian.plucker_map ρ.toRingHom (Net.graph w x) q).symm.trans
    ((congrArg (fun M => Grassmannian.plucker M q) zero).trans (values_apply _ q).symm))

set_option maxHeartbeats 480000 in
theorem through_graph [IsIntegral Y]
    (i : Y ⟶ AlgebraicGeometry.Proj (polyGrading k 13)) [IsClosedImmersion i]
    (a : Fin 14) [Nonempty (subschemeChart i a)]
    (b : Coordinates k) (hb : Submodule.span k (Set.range b) = ⊤)
    (w : chart i a) (x : Fin 3 → Fin 4 → chart i a)
    (read : ∀ q : Column, w^2 * normalized i a (b (position q)).val =
      Grassmannian.plucker (Net.graph w x) q) :
    letI := chartAlgebra i a
    ∀ ρ : chart i a →ₐ[k] k, ρ w = 1 → (∀ r d, ρ (x r d) = 0) →
      ThroughInitial (i ≫ embedding b hb) := by
  letI := chartAlgebra i a
  intro ρ ew ex d F inc
  let φ : MvPolynomial (Fin 14) k →ₐ[k] chart i a := aeval (PointProjAtlas.coordRatio i a)
  have read' : (fun t => φ (b t).val) = fun t => normalized i a (b t).val :=
    funext fun _ => evaluate_ratios i a _
  rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le] at inc
  change (PanelB.LinearSection.equationIdeal orderedDimension d F).comap (embedding b hb) ≤ i.ker at inc
  rw [equation_comap] at inc
  have van := (QuadricNet.equationIdeal_le_iff_chart i a (restrictForm b F)).mp inc
  change normalized i a (restrictForm b F).val = 0 at van
  rw [← evaluate_ratios i a] at van
  change φ (aeval (fun t => (b t).val) F.val) = 0 at van
  rw [comp_aeval_apply,read'] at van
  have ev := congrArg ρ van
  rw [comp_aeval_apply,mark_graph ρ w x ew ex _ read,map_zero] at ev
  exact ev

private theorem at_zero (p : MvPolynomial (Fin orderedDimension) k)
    (d : ℕ) (F : polyGrading k orderedDimension d)
    (eq : dehomCoeff k (position initial) F.val = p) :
    eval 0 (substitution k initial p) = aeval (values (Net.graph (1 : k) 0)) F.val := by
  let φ : GenusTwelve.Polys k initial →ₐ[k] k := aeval 0
  have origin : (GenusTwelve.universalFrame k initial).map φ.toRingHom =
      Net.graph (1 : k) 0 := by
    ext i j
    change φ (Grassmannian.chartMatrix (k := 4) (n := 7) initial X i j) = _
    refine Fin.addCases (m := 3) (n := 4) (fun r => ?_) (fun r => ?_) j
    · change φ (Grassmannian.chartMatrix (k := 4) (n := 7) initial X i (initial r)) = _
      rw [Grassmannian.chartMatrix_apply_self]
      simp [Net.graph,apply_ite φ]
    · have h : Fin.natAdd 3 r ∉ Set.range initial := by
        rintro ⟨b,e⟩
        have h := congrArg Fin.val e
        change b.val = 3 + r.val at h
        omega
      rw [Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) initial _ _ h]
      simp only [φ,aeval_X,Net.graph,Fin.append_right,Matrix.of_apply,Pi.zero_apply]
  have values₀ : (fun i => φ (values (GenusTwelve.universalFrame k initial) i)) =
      values (Net.graph (1 : k) 0) := by
    rw [← origin]
    exact funext fun _ =>
      (Grassmannian.plucker_map φ.toRingHom (GenusTwelve.universalFrame k initial) _).symm
  have read : aeval (values (GenusTwelve.universalFrame k initial)) F.val =
      substitution k initial p := by
    rw [← eq]
    exact DFunLike.congr_fun (cell_substitution k initial) F.val
  have val := congrArg φ read.symm
  rw [comp_aeval_apply,values₀] at val
  simpa only [φ,aeval_eq_eval] using val

private theorem read_origin [IsIntegral Y] (j : Y ⟶ GenusTwelve.Plane k)
    [IsClosedImmersion j] (mark : ThroughInitial j)
    (p : MvPolynomial (Fin orderedDimension) k)
    (hp : eval 0 (substitution k initial p) ≠ 0) :
    Nonempty (subschemeChart j (position initial)) ∧
      chartPresentation j (position initial) p ≠ 0 := by
  have ne : Nonempty (subschemeChart j (position initial)) := by
    refine ⟨⟨genericPoint Y,?_⟩⟩
    change (orderedVariable k initial).val ∉ (j (genericPoint Y)).asHomogeneousIdeal
    intro mem
    have v := mark 1 _ (equation_of_generic j 1 (orderedVariable k initial) mem)
    change aeval (R := k) (values (Net.graph (1 : k) 0)) (X (position initial)) = 0 at v
    rw [aeval_X,values_apply,pivot_value,one_pow] at v
    exact one_ne_zero v
  refine ⟨ne,fun van => ?_⟩
  letI := ne
  obtain ⟨q,hq⟩ := dehom_surjective k (position initial) p
  obtain ⟨d,F,hF⟩ := homogenize_at (position initial) q
  have e := hF.trans hq
  have inc : equationIdeal F ≤ j.ker :=
    (QuadricNet.equationIdeal_le_iff_chart j (position initial) F).mpr
      ((congrArg (chartPresentation j (position initial)) e).trans van)
  exact hp ((at_zero p d F e).trans (mark d F inc))

set_option maxHeartbeats 480000 in
/-- The selected native smooth minor contains the generic point of
the original closed image. -/
theorem meets_minor [IsIntegral Y] (B : GenusTwelve.Net k) (reg : RegularInitial B)
    (g : Y ⟶ total B) [IsClosedImmersion (g ≫ embed B)] (mark : ThroughInitial (g ≫ embed B)) :
    ∃ e : Fin 9 ↪ ChartVars.{u} initial, g (genericPoint Y) ∈ minorOpen B initial e := by
  obtain ⟨e,he⟩ := reg
  let δ := (Matrix.of fun a b : Fin 9 => pderiv (e a) (equations B initial b)).det
  have nz : eval 0 δ ≠ 0 := by
    unfold δ
    rw [RingHom.map_det]
    exact he
  obtain ⟨p,hp⟩ := GenusTwelve.substitution_surjective k initial δ
  obtain ⟨ne,n⟩ := read_origin (g ≫ embed B) mark p (by rw [hp]; exact nz)
  letI := ne
  obtain ⟨y,hit⟩ := GenusSeven.Spinor.affine_point_of_nonzero_sections
    (isAffineOpen_subschemeChart (g ≫ embed B) (position initial)) inferInstance
  have mem := hit _ n
  have active : g y ∈ minorOpen B initial e := by
    apply g.mem_preimage.mp
    unfold minorOpen
    rw [Scheme.preimage_basicOpen]
    have eq : chartEquiv B initial (jacobian (equations B initial) e) =
        chartPresentation (embed B) (position initial) p := by
      have lift : jacobian (equations B initial) e = GenusTwelve.quotientMap B initial p :=
        congrArg (Ideal.Quotient.mk _) hp.symm
      rw [lift]
      exact GenusTwelve.suppliedChart_apply (embed B) B
        (GenusTwelve.familyIdeal B).ker_subschemeι initial p
    rw [eq]
    exact mem
  refine ⟨e,?_⟩
  exact (genericPoint_specializes y).mem_open (g ⁻¹ᵁ minorOpen B initial e).isOpen active

theorem meets_smooth [IsIntegral Y] (B : GenusTwelve.Net k) (reg : RegularInitial B)
    (g : Y ⟶ total B) [IsClosedImmersion (g ≫ embed B)] (mark : ThroughInitial (g ≫ embed B)) :
    ∃ U : (total B).Opens, g (genericPoint Y) ∈ U ∧
      SmoothOfRelativeDimension 3 (U.ι ≫ project B) := by
  obtain ⟨e,he⟩ := meets_minor B reg g mark
  exact ⟨minorOpen B initial e,he,smooth_minor B initial e⟩

end FanoThreefolds.PanelE.GenusTwelveRecognition.Ordered
