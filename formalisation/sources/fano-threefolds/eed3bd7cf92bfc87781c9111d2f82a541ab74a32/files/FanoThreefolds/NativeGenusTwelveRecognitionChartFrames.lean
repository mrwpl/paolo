import FanoThreefolds.NativeGenusTwelveRecognitionJacobianRank
import FanoThreefolds.NativeGenusTwelveConstructionFamilySmooth
import FanoThreefolds.NativeGenusNineConstructionTwistFrames

/-! The normalized frames on the actual source and their changes on every
overlap. The formulas use all ordered minors, including those outside the
two selected pivots. -/

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio leftRes rightRes ratio_transition)
open FanoThreefolds.PanelE.GenusNine.Adjacent (ratioUnit ratioUnit_val)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
noncomputable section
open GenusTwelve (Column ChartVars Net mapNet Polys universalFrame equations orderedDimension
  position quotientMap substitution)
open GenusTwelve.Reference (Normalized homogeneous_frame)
open GenusTwelve.Family (total embed chart chartEquiv)
open Pivot
attribute [local instance] MvPolynomial.gradedAlgebra

section Algebra
variable {R : Type v} [CommRing R]

theorem normalized_iff (X : FrameM R) (q : Column) :
    Normalized X q ↔ X * sel R q = 1 := by
  rw [read_frame]
  constructor
  · intro h
    ext i j
    rw [Matrix.submatrix_apply,id_eq,Matrix.one_apply]
    exact h i j
  · intro h i j
    exact (congrArg (fun U : Block R => U i j) h).trans Matrix.one_apply

private theorem read_free (X : FrameM R) (q : Column) (n : Normalized X q)
    (j : Fin 7) (h : j ∉ Set.range q) (i : Three) :
    Grassmannian.plucker X (q.setValue i j) = X i j := by
  let v : ChartVars.{v} q → R := fun a => X a.down.2 a.down.1.val
  have eq : Grassmannian.chartMatrix (k := 4) (n := 7) q v = X := by
    ext i t
    by_cases ht : t ∈ Set.range q
    · obtain ⟨a,rfl⟩ := ht
      rw [Grassmannian.chartMatrix_apply_self,n i a]
    · exact Grassmannian.chartMatrix_apply_of_notMem (k := 4) (n := 7) q v i ht
  exact (congrArg (fun M : FrameM R => Grassmannian.plucker M (q.setValue i j)) eq.symm).trans
    (Grassmannian.plucker_chartMatrix_setValue (k := 4) (n := 7) q v h i)

private theorem normalized_ext (X Y : FrameM R) (q : Column)
    (nx : Normalized X q) (ny : Normalized Y q)
    (e : ∀ i, Grassmannian.plucker X i = Grassmannian.plucker Y i) : X = Y := by
  ext i j
  by_cases h : j ∈ Set.range q
  · obtain ⟨a,rfl⟩ := h
    rw [nx i a,ny i a]
  · exact (read_free X q nx j h i).symm.trans
      ((e _).trans (read_free Y q ny j h i))

theorem normalize (X N : FrameM R) (q : Column) (nx : Normalized X q) (c : R)
    (comp : ∀ i, Grassmannian.plucker N i * c = Grassmannian.plucker X i) :
    let A := N * sel R q
    A⁻¹ * A = 1 ∧ N = A * X := by
  intro A
  have fix : A.det * c = 1 := by
    dsimp only [A]
    rw [read_frame]
    exact (comp q).trans nx.self_minor
  have unit := isUnit_iff_exists_inv.mpr (show ∃ r, A.det * r = 1 from ⟨c,fix⟩)
  have dn : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A unit
  have nd : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A unit
  have hdet : (A⁻¹).det = c := by
    apply unit.mul_right_inj.mp
    rw [← Matrix.det_mul,nd,Matrix.det_one,fix]
  have norm : Normalized (A⁻¹ * N) q := by
    rw [normalized_iff,Matrix.mul_assoc]
    exact dn
  have eq : A⁻¹ * N = X := by
    refine normalized_ext _ _ q norm nx ?_
    intro i
    rw [Grassmannian.plucker_mul,hdet,mul_comm]
    exact comp i
  exact ⟨dn,by rw [← eq,← Matrix.mul_assoc,nd,Matrix.one_mul]⟩

theorem values_map {S : Type*} [CommRing S] (φ : R →+* S) (B : Net R) (X : FrameM R) :
    values (mapNet φ B) (X.map φ) = φ ∘ values B X := by
  funext i
  exact (GenusTwelve.rowPair_map φ (B i.2) X (front i.1) (back i.1)).symm

end Algebra

variable {k : Type u} [Field k] {Y : Scheme.{u}} (B : Net k) (g : Y ⟶ total B)

abbrev ambient := g ≫ embed B
abbrev base := ambient B g ≫ projToSpecCoeff k orderedDimension
abbrev cell (q : Column) := subschemeChart (ambient B g) (position q)
abbrev overlap (q r : Column) := cell B g q ⊓ cell B g r
abbrev left (q r : Column) := leftRes (ambient B g) (position q) (position r)
abbrev right (q r : Column) := rightRes (ambient B g) (position q) (position r)
abbrev factor (q r : Column) := ratioUnit (ambient B g) (position q) (position r)
abbrev polynomialMap (q : Column) : Polys k q →+* Γ(Y,cell B g q) :=
  (g.app (chart B q)).hom.comp ((chartEquiv B q).toRingHom.comp
    (Ideal.Quotient.mk (Ideal.span (Set.range (equations B q)))))
abbrev frame (q : Column) : FrameM Γ(Y,cell B g q) :=
  (universalFrame k q).map (polynomialMap B g q)
abbrev coeff (q : Column) : k →+* Γ(Y,cell B g q) :=
  (polynomialMap B g q).comp C
abbrev forms (q : Column) := mapNet (coeff B g q) B

theorem read_poly (q : Column) (p : MvPolynomial (Fin orderedDimension) k) :
    polynomialMap B g q (substitution k q p) =
      chartPresentation (ambient B g) (position q) p := by
  have eq : GenusTwelve.Family.chartEquiv B q (quotientMap B q p) =
      chartPresentation (embed B) (position q) p :=
    GenusTwelve.suppliedChart_apply (embed B) B (GenusTwelve.familyIdeal B).ker_subschemeι q p
  have pulled := congrArg (g.app (chart B q)).hom eq
  exact pulled

theorem onto [IsClosedImmersion g] (q : Column) : Function.Surjective (polynomialMap B g q) :=
  (g.app_surjective (chart B q) (isAffineOpen_subschemeChart (embed B) (position q))).comp
    ((chartEquiv B q).surjective.comp Ideal.Quotient.mk_surjective)

theorem read_coeff (q : Column) (a : k) :
    coeff B g q a = chartPresentation (ambient B g) (position q) (C a) := by
  rw [← read_poly,GenusTwelve.substitution_C]
  rfl

theorem read_plucker (q r : Column) :
    Grassmannian.plucker (frame B g q) r =
      coordRatio (ambient B g) (position q) (position r) := by
  rw [frame,Grassmannian.plucker_map,coordRatio,← read_poly,GenusTwelve.substitution_dehom_X]

theorem normalized (q : Column) : Normalized (frame B g q) q :=
  (homogeneous_frame q).map (polynomialMap B g q)

theorem isotropic (q : Column) : values (forms B g q) (frame B g q) = 0 := by
  let f := polynomialMap B g q
  have kill (i : Fin 9) : f (equations B q i) = 0 := by
    have z : Ideal.Quotient.mk (Ideal.span (Set.range (equations B q))) (equations B q i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
    exact (congrArg ((g.app (chart B q)).hom.comp (chartEquiv B q).toRingHom) z).trans (map_zero _)
  change values (mapNet f (mapNet C B)) ((universalFrame k q).map f) = 0
  rw [values_map]
  funext i
  obtain ⟨j,rfl⟩ := rowOrder.surjective i
  let a := (finProdFinEquiv (m := 3) (n := 3)).symm j
  exact (congrArg f (values_apply (mapNet C B) (universalFrame k q) a.2 a.1)).trans (kill j)

abbrev Xleft (q r : Column) : FrameM Γ(Y,overlap B g q r) :=
  (frame B g q).map (left B g q r)
abbrev Xright (q r : Column) : FrameM Γ(Y,overlap B g q r) :=
  (frame B g r).map (right B g q r)
abbrev transition (q r : Column) : Block Γ(Y,overlap B g q r) :=
  Xright B g q r * sel Γ(Y,overlap B g q r) q
abbrev common (q r : Column) := mapNet (right B g q r) (forms B g r)

theorem common_eq (q r : Column) :
    mapNet (left B g q r) (forms B g q) = common B g q r := by
  funext t i j
  change left B g q r (coeff B g q (B t i j)) = right B g q r (coeff B g r (B t i j))
  rw [read_coeff,read_coeff]
  exact (PointProjAtlas.constant_transition (ambient B g) (position q) (position r) _).symm

theorem transition_det (q r : Column) :
    (transition B g q r).det = (factor B g q r).val := by
  rw [transition,read_frame]
  change Grassmannian.plucker (Xright B g q r) q = _
  rw [Xright,Grassmannian.plucker_map,read_plucker]
  exact (ratioUnit_val (ambient B g) (position q) (position r)).symm

theorem change_frame (q r : Column) :
    (transition B g q r)⁻¹ * transition B g q r = 1 ∧
      Xright B g q r = transition B g q r * Xleft B g q r := by
  refine normalize (Xleft B g q r) (Xright B g q r) q ((normalized B g q).map (left B g q r))
    (left B g q r (coordRatio (ambient B g) (position q) (position r))) ?_
  intro v
  rw [Xright,Grassmannian.plucker_map,read_plucker B g r v,
    Xleft,Grassmannian.plucker_map,read_plucker B g q v]
  exact ratio_transition (ambient B g) (position q) (position r) (position v)

theorem normalized_right (q r : Column) :
    Xright B g q r * sel Γ(Y,overlap B g q r) r = 1 :=
  (normalized_iff (Xright B g q r) r).mp ((normalized B g r).map (right B g q r))

theorem common_isotropic (q r : Column) :
    values (common B g q r) (Xright B g q r) = 0 := by
  rw [common,Xright,values_map,isotropic]
  funext i
  exact map_zero _

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Chart
