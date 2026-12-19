import FanoThreefolds.NativeGenusTwelveConstructionReferenceSmooth
import FanoThreefolds.NativeGenusTenConstructionBoundaryOverlap
import FanoThreefolds.NativeGenusSevenConstructionAffineGenericPoint
import FanoThreefolds.PanelBRestartConstructionBoundaryCharts
import Mathlib.Algebra.MvPolynomial.Division
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (coordRatio overlap_eq_basicOpen overlap_localizations)
open FanoThreefolds.PanelE.GenusSeven.Spinor (affine_point_of_nonzero_sections)
open FanoThreefolds.PanelE.GenusTen.Adjoint (regular_mod_boundary)

universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The first affine ring injects into the overlap with the second whenever
its overlap coordinate is regular. -/
theorem domain_from_cell {k : Type u} [Field k] {Y : Scheme.{u}}
    (j : Y ⟶ Plane k) [IsClosedImmersion j] (a b : Column)
    (dom : IsDomain Γ(Y,cell j b)) (x : Y) (hx : x ∈ cell j a ⊓ cell j b)
    (reg : ratio j a b ∈ nonZeroDivisors Γ(Y,cell j a)) : IsDomain Γ(Y,cell j a) := by
  let U := cell j a
  let V := cell j b
  let W := U ⊓ V
  have nz : ratio j b a ≠ 0 := by
    intro h
    have hit : x ∈ Y.basicOpen (ratio j b a) := by
      rw [ratio,← overlap_eq_basicOpen,inf_comm]
      exact hx
    rw [h,Scheme.basicOpen_zero] at hit
    exact hit.elim
  have overlap : IsDomain Γ(Y,W) := by
    letI : IsDomain Γ(Y,V) := dom
    letI : Algebra Γ(Y,V) Γ(Y,W) :=
      (Y.presheaf.map (homOfLE (inf_le_right : W ≤ V)).op).hom.toAlgebra
    letI : IsLocalization.Away (ratio j b a) Γ(Y,W) :=
      (overlap_localizations j (position a) (position b)).2
    exact IsLocalization.isDomain_of_le_nonZeroDivisors _
      (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  letI : IsDomain Γ(Y,W) := overlap
  letI : Algebra Γ(Y,U) Γ(Y,W) :=
    (Y.presheaf.map (homOfLE (inf_le_left : W ≤ U)).op).hom.toAlgebra
  letI : IsLocalization.Away (ratio j a b) Γ(Y,W) :=
    (overlap_localizations j (position a) (position b)).1
  exact Function.Injective.isDomain (algebraMap Γ(Y,U) Γ(Y,W))
    (IsLocalization.injective _ (Submonoid.powers_le.mpr reg))

variable (k : Type u) [Field k]

abbrev cellRing (c : Column) := Γ(member k,cell (inclusion k) c)
abbrev memberKer : (inclusion k).ker = familyIdeal (net k) :=
  Scheme.IdealSheafData.ker_subschemeι _

def cellEquiv (c : Column) : FrameRing k c ≃+* cellRing k c :=
  suppliedChart (inclusion k) (net k) (memberKer k) c

theorem cellEquiv_minor (c v : Column) :
    cellEquiv k c (Grassmannian.plucker (taut k c) v) = ratio (inclusion k) c v := by
  have eq : Grassmannian.plucker (taut k c) v =
      quotientMap (net k) c (dehomCoeff k (position c) (X (position v))) := by
    rw [taut,Grassmannian.plucker_map]
    exact (quotientMap_dehom_X (net k) c v).symm
  rw [eq]
  exact suppliedChart_apply (inclusion k) (net k) (memberKer k) c _

theorem read_minor {A : Type u} [CommRing A] (c v : Column)
    (e : FrameRing k c ≃+* A) (M : Frame A) (he : (taut k c).map e.toRingHom = M) :
    ((cellEquiv k c).symm.trans e) (ratio (inclusion k) c v) = Grassmannian.plucker M v := by
  rw [← cellEquiv_minor, RingEquiv.trans_apply,RingEquiv.symm_apply_apply,← he,
    Grassmannian.plucker_map]
  rfl

def pRead := (cellEquiv k p).symm.trans (p_equiv k).choose
def qRead := (cellEquiv k q).symm.trans (q_equiv k).choose

theorem pRead_minor (v : Column) :
    pRead k (ratio (inclusion k) p v) = Grassmannian.plucker (pModel k) v :=
  read_minor k p v _ _ (p_equiv k).choose_spec.2

theorem qRead_minor (v : Column) :
    qRead k (ratio (inclusion k) q v) = Grassmannian.plucker (qModel k) v :=
  read_minor k q v _ _ (q_equiv k).choose_spec.2

theorem p_domain : IsDomain (cellRing k p) := (pRead k).toMulEquiv.isDomain _

private theorem sample [CharZero k] (i : Fin 4) :
    Grassmannian.plucker (pFrame (1 : k) 0 1) (pivot i) ≠ 0 := by
  rw [← minorAt_column]
  fin_cases i
  · change minorAt _ 0 1 2 ≠ 0
    norm_num [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]
  · change minorAt _ 0 1 3 ≠ 0
    norm_num [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]
  · change minorAt _ 3 5 6 ≠ 0
    norm_num [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]
  · change minorAt _ 4 5 6 ≠ 0
    norm_num [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]

theorem common_point [CharZero k] :
    ∃ x : member k, ∀ i : Fin 4, x ∈ cell (inclusion k) (pivot i) := by
  obtain ⟨x,hx⟩ := affine_point_of_nonzero_sections
    (isAffineOpen_subschemeChart (inclusion k) (position p)) (p_domain k)
  refine ⟨x, fun i => ?_⟩
  have nz : ratio (inclusion k) p (pivot i) ≠ 0 := by
    intro hz
    let φ : PRing k →+* k := eval fun a => ![1,0,1] a.down
    have v : (pModel k).map φ = pFrame (1 : k) 0 1 := by
      rw [pModel,pFrame_map]
      simp only [pX,φ,eval_X]
      rfl
    apply sample k i
    rw [← v, Grassmannian.plucker_map,← pRead_minor,hz,map_zero,map_zero]
  have hit := hx _ nz
  rw [ratio,← overlap_eq_basicOpen] at hit
  exact hit.2

theorem qIdeal_eq : qIdeal k = Ideal.span {qEquation k 0} := by
  have ran : Set.range (qEquation k) = {qEquation k 0} := by
    ext f
    constructor
    · rintro ⟨i,rfl⟩
      exact Set.mem_singleton _
    · intro h
      exact ⟨0,(Set.mem_singleton_iff.mp h).symm⟩
  rw [qIdeal,ran]

theorem q_nondiv : ¬ qVar k 2 ∣ qEquation k 0 := by
  let φ : QPoly k →+* k := eval fun a => ![1,0,0,0] a.down
  rintro ⟨t,ht⟩
  have h := congrArg φ ht
  have hz : φ (qVar k 2) = 0 := by simp [φ,qVar]
  have hu : φ (qVar k 0) = 1 := by simp [φ,qVar]
  have hv : φ (qVar k 1) = 0 := by simp [φ,qVar]
  rw [qEquation,relation_map,map_mul,hz,hu,hv] at h
  simp [relation] at h

theorem q_overlap_regular :
    ratio (inclusion k) q p ∈ nonZeroDivisors (cellRing k q) := by
  let f := (qRead k).symm.toRingHom.comp (Ideal.Quotient.mk (qIdeal k))
  have sur : Function.Surjective f := (qRead k).symm.surjective.comp Ideal.Quotient.mk_surjective
  have ker : RingHom.ker f = Ideal.span {qEquation k 0} := by
    rw [← qIdeal_eq]
    ext x
    change (qRead k).symm (Ideal.Quotient.mk (qIdeal k) x) = 0 ↔ x ∈ qIdeal k
    rw [(qRead k).symm.map_eq_zero_iff,Ideal.Quotient.eq_zero_iff_mem]
  have val : f (qVar k 2) = ratio (inclusion k) q p := by
    apply (qRead k).injective
    change qRead k ((qRead k).symm (qX k 2)) = _
    rw [RingEquiv.apply_symm_apply,qRead_minor,qModel,p_minor_qFrame]
  rw [← val]
  exact regular_mod_boundary f sur ker MvPolynomial.X_prime (q_nondiv k)

theorem q_domain [CharZero k] : IsDomain (cellRing k q) := by
  obtain ⟨x,hx⟩ := common_point k
  exact domain_from_cell (inclusion k) q p (p_domain k) x ⟨hx 1,hx 0⟩ (q_overlap_regular k)

def mirroredRead {a b : Column} (opp : opposite a b) : cellRing k b ≃+* cellRing k a :=
  ((cellEquiv k b).symm.trans (opposite_equiv k opp).choose).trans (cellEquiv k a)

theorem cell_domain [CharZero k] (i : Fin 4) : IsDomain (cellRing k (pivot i)) := by
  fin_cases i
  · exact p_domain k
  · exact q_domain k
  · letI := q_domain k
    exact (mirroredRead k opposite_qr).toMulEquiv.isDomain _
  · letI := p_domain k
    exact (mirroredRead k opposite_ps).toMulEquiv.isDomain _

theorem integral [CharZero k] : IsIntegral (member k) := by
  obtain ⟨x,hx⟩ := common_point k
  refine PanelB.Plucker.integral_of_common_charts
    (fun i => cell (inclusion k) (pivot i)) (reference_cover (inclusion k) (memberKer k).ge) ?_ x hx
  intro i
  letI := cell_domain k i
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart (inclusion k) (position (pivot i))).isoSpec.inv

theorem dimension [IsAlgClosed k] [CharZero k] : topologicalKrullDim (member k) = 3 := by
  letI := smooth_three k
  letI : Nonempty (member k) := ⟨(common_point k).choose⟩
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 3 (structureMap k)

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
