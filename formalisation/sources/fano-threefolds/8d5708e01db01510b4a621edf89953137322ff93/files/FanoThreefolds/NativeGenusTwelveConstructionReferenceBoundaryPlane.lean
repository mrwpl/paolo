import FanoThreefolds.NativeGenusTwelveConstructionReferenceRestriction

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.PointProjAtlas (overlap_eq_basicOpen)
open FanoThreefolds.PanelE.GenusSeven.Spinor (affine_point_of_nonzero_sections)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

abbrev BRing := MvPolynomial (Vars.{u} 2) k
abbrev bX (i : Fin 2) : BRing k := X (ULift.up i)
abbrev bModel := boundaryFrame (bX k 0) (bX k 1)

def bEvalRaw : QPoly k →+* BRing k :=
  eval₂Hom C (fun i => ![-2 * (bX k 0)^2,bX k 0,0,bX k 1] i.down)

def bEval : QRing k →+* BRing k :=
  Ideal.Quotient.lift _ (bEvalRaw k) (by
    have sub : qIdeal k ≤ RingHom.ker (bEvalRaw k) := by
      rw [qIdeal_eq]
      apply Ideal.span_le.mpr
      apply Set.singleton_subset_iff.mpr
      apply RingHom.mem_ker.mpr
      rw [qEquation,relation_map]
      simp [bEvalRaw,qVar,relation]
      <;> ring
    exact fun _ h => RingHom.mem_ker.mp (sub h))

theorem bEval_C (a : k) : bEval k (qCoef k a) = C a := by
  change bEvalRaw k (C a) = C a
  rw [bEvalRaw,eval₂Hom_C]

theorem bEval_X (i : Fin 4) :
    bEval k (qX k i) = ![-2 * (bX k 0)^2,bX k 0,0,bX k 1] i := by
  change bEvalRaw k (qVar k i) = _
  rw [bEvalRaw,qVar,eval₂Hom_X']

theorem bEval_frame : (qModel k).map (bEval k) = bModel k := by
  rw [qModel,qFrame_map,bEval_X,bEval_X,bEval_X,bEval_X]
  rfl

def bLift : BRing k →+* QRing k := eval₂Hom (qCoef k) (fun i => ![qX k 1,qX k 3] i.down)

theorem bLift_C (a : k) : bLift k (C a) = qCoef k a := by rw [bLift,eval₂Hom_C]

theorem bLift_X (i : Fin 2) : bLift k (bX k i) = ![qX k 1,qX k 3] i := by
  rw [bLift,bX,eval₂Hom_X']

theorem bEval_surjective : Function.Surjective (bEval k) := by
  have id : (bEval k).comp (bLift k) = RingHom.id (BRing k) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact (congrArg (bEval k) (bLift_C k a)).trans (bEval_C k a)
    · rintro ⟨i⟩
      change bEval k (bLift k (bX k i)) = bX k i
      rw [bLift_X]
      fin_cases i
      · exact bEval_X k 1
      · exact bEval_X k 3
  exact fun x => ⟨bLift k x,DFunLike.congr_fun id x⟩

private theorem first_at_zero {S : Type u} [CommRing S] (f : QRing k →+* S)
    (hz : f (qX k 2) = 0) : f (qX k 0) = -2 * (f (qX k 1))^2 := by
  have rel := (relation_map (R := QRing k) (S := S) f
    (qX k 0) (qX k 1) (qX k 2) (qX k 3)).symm.trans
    ((congrArg f (qX_relation k)).trans (map_zero f))
  rw [hz,relation,mul_zero,zero_mul,add_zero] at rel
  linear_combination rel

private theorem map_neg_two_square {A S : Type u} [CommRing A] [CommRing S] (f : A →+* S)
    (x : A) : f (-2 * x^2) = -2 * (f x)^2 := by
  rw [map_mul,map_neg,map_ofNat,map_pow]

/-- Elimination of the first q-coordinate is valid modulo the entire ideal
of the boundary, over any field. -/
theorem bEval_kernel : RingHom.ker (bEval k) = Ideal.span {qX k 2} := by
  let J : Ideal (QRing k) := Ideal.span {qX k 2}
  let π : QRing k →+* (QRing k ⧸ J) := Ideal.Quotient.mk J
  have zero : π (qX k 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  have first : π (qX k 0) = -2 * (π (qX k 1))^2 :=
    first_at_zero k (S := QRing k ⧸ J) (f := π) zero
  have comp : (π.comp (bLift k)).comp (bEval k) = π := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change π (bLift k (bEval k (qCoef k a))) = π (qCoef k a)
      rw [bEval_C,bLift_C]
    · rintro ⟨i⟩
      change π (bLift k (bEval k (qX k i))) = π (qX k i)
      rw [bEval_X]
      fin_cases i
      · let f : BRing k →+* (QRing k ⧸ J) := π.comp (bLift k)
        have lift : f (bX k 0) = π (qX k 1) := congrArg π (bLift_X k 0)
        have square : f (-2 * (bX k 0)^2) = -2 * (f (bX k 0))^2 :=
          map_neg_two_square (A := BRing k) (S := QRing k ⧸ J) (f := f) (bX k 0)
        change f (-2 * (bX k 0)^2) = π (qX k 0)
        rw [square,lift,first]
      · exact congrArg π (bLift_X k 0)
      · change π (bLift k 0) = π (qX k 2)
        rw [zero,map_zero,map_zero]
      · exact congrArg π (bLift_X k 1)
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π x = 0
    rw [← comp,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  · apply Ideal.span_le.mpr
    exact Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (bEval_X k 2))

private theorem regular_ne_zero {A : Type u} [CommRing A] (d : IsDomain A)
    (x : A) (hx : x ∈ nonZeroDivisors A) : x ≠ 0 := by
  letI : IsDomain A := d
  exact nonZeroDivisors.ne_zero hx

theorem qX_prime [CharZero k] : Prime (qX k 2) := by
  have ne : qX k 2 ≠ 0 := by
    have h := regular_ne_zero (A := cellRing k q) (q_domain k)
      (ratio (inclusion k) q p) (q_overlap_regular k)
    have val := qRead_minor k p
    rw [qModel,p_minor_qFrame] at val
    rw [← val]
    exact fun hz => h ((qRead k).map_eq_zero_iff.mp hz)
  rw [← Ideal.span_singleton_prime ne,← bEval_kernel]
  exact RingHom.ker_isPrime _

abbrev qToBoundary := cutFrom (inclusion k) (axis k p) (qRead k)

theorem qToBoundary_kernel : RingHom.ker (qToBoundary k) = Ideal.span {qX k 2} := by
  rw [qToBoundary,cutFrom_kernel]
  change Ideal.span {qRead k (ratio (inclusion k) q p)} = _
  rw [qRead_minor,qModel,p_minor_qFrame]

theorem boundary_equiv :
    ∃ e : BCell k q ≃+* BRing k, ∀ a, e (qToBoundary k a) = bEval k a :=
  GenusNine.exists_presentation_equiv (qToBoundary k) (bEval k)
    (cutFrom_surjective _ _ _) (bEval_surjective k) ((qToBoundary_kernel k).trans (bEval_kernel k).symm)

def bRead := (boundary_equiv k).choose

theorem bRead_minor (v : Column) :
    bRead k (ratio (boundaryEmbedding k) q v) = Grassmannian.plucker (bModel k) v := by
  have val : qToBoundary k (Grassmannian.plucker (qModel k) v) =
      ratio (boundaryEmbedding k) q v := by
    rw [← qRead_minor]
    exact cutFrom_ratio _ _ _ _
  rw [← val,← bEval_frame,Grassmannian.plucker_map]
  exact (boundary_equiv k).choose_spec _

theorem boundary_q_domain : IsDomain (BCell k q) := (bRead k).toMulEquiv.isDomain _

theorem bModel_sample [CharZero k] (i : Fin 3) :
    Grassmannian.plucker (bModel k) (pivot i.succ) ≠ 0 := by
  let φ : BRing k →+* k := eval (fun a => ![1,0] a.down)
  have v : (bModel k).map φ = boundaryFrame (1 : k) 0 := by
    rw [bModel,boundaryFrame,qFrame_map]
    simp [φ,bX,boundaryFrame,map_ofNat]
  intro hz
  have h : Grassmannian.plucker (boundaryFrame (1 : k) 0) (pivot i.succ) = 0 := by
    rw [← v,Grassmannian.plucker_map,hz,map_zero]
  fin_cases i
  · change Grassmannian.plucker (boundaryFrame (1 : k) 0) q = 0 at h
    exact one_ne_zero ((q_minor_qFrame _ _ _ _).symm.trans h)
  · change Grassmannian.plucker (boundaryFrame (1 : k) 0) r = 0 at h
    norm_num [r_minor_boundary,rValue] at h
  · change Grassmannian.plucker (boundaryFrame (1 : k) 0) s = 0 at h
    norm_num [s_minor_boundary,rValue,residual] at h

theorem boundary_point [CharZero k] :
    ∃ x : (boundary k).subscheme, ∀ i : Fin 3, x ∈ cell (boundaryEmbedding k) (pivot i.succ) := by
  obtain ⟨x,hx⟩ := affine_point_of_nonzero_sections
    (isAffineOpen_subschemeChart (boundaryEmbedding k) (position q)) (boundary_q_domain k)
  refine ⟨x, fun i => ?_⟩
  have nz : ratio (boundaryEmbedding k) q (pivot i.succ) ≠ 0 := fun hz =>
    bModel_sample k i ((bRead_minor k _).symm.trans ((congrArg (bRead k) hz).trans (map_zero _)))
  have hit := hx _ nz
  rw [ratio,← overlap_eq_basicOpen] at hit
  exact hit.2

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
