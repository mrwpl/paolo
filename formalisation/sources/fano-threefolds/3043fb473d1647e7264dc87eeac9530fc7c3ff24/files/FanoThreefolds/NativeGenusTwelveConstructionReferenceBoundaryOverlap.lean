import FanoThreefolds.NativeGenusTwelveConstructionReferenceBoundaryPlane

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open FanoThreefolds.PanelE.GenusTen.Adjoint (regular_mod_boundary)
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A principal open containing a schematically dense principal open is
itself schematically dense, including in the presence of nilpotents. -/
theorem regular_from_vanishing {A : Type u} [CommRing A] {a b : A}
    (ha : a ∈ nonZeroDivisors A)
    (h : ∀ P : Ideal A, P.IsPrime → b ∈ P → a ∈ P) :
    b ∈ nonZeroDivisors A := by
  have rad : a ∈ (Ideal.span {b}).radical := by
    rw [Ideal.radical_eq_sInf,Ideal.mem_sInf]
    intro P hp
    exact h P hp.2 (hp.1 (Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp rad
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp hn
  have nz := (nonZeroDivisors A).pow_mem ha n
  rw [ht] at nz
  exact (mul_mem_nonZeroDivisors.mp nz).1

theorem mirror_minor {A : Type u} [CommRing A] (M : Frame A)
    {a b : Column} (opp : opposite a b) :
    Grassmannian.plucker (mirror M) b = Grassmannian.plucker M a := by
  have h : (mirror M).submatrix id b = (M.submatrix id a).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    change M i.rev (b j).rev = M i.rev (a j.rev)
    rw [opp j]
  rw [Grassmannian.plucker,h,Matrix.det_submatrix_equiv_self] <;> rfl

variable (k : Type u) [Field k]

theorem mirroredRead_minor {a b v w : Column} (ab : opposite a b) (vw : opposite v w) :
    mirroredRead k ab (ratio (inclusion k) b w) = ratio (inclusion k) a v := by
  rw [mirroredRead,RingEquiv.trans_apply,
    read_minor k b w _ _ (opposite_equiv k ab).choose_spec.2,
    mirror_minor _ vw,cellEquiv_minor]

def rRead := (mirroredRead k opposite_qr).trans (qRead k)
def sRead := (mirroredRead k opposite_ps).trans (pRead k)

theorem rRead_minor {v w : Column} (h : opposite v w) :
    rRead k (ratio (inclusion k) r w) = Grassmannian.plucker (qModel k) v := by
  rw [rRead,RingEquiv.trans_apply,mirroredRead_minor k opposite_qr h,qRead_minor]

theorem sRead_minor {v w : Column} (h : opposite v w) :
    sRead k (ratio (inclusion k) s w) = Grassmannian.plucker (pModel k) v := by
  rw [sRead,RingEquiv.trans_apply,mirroredRead_minor k opposite_ps h,pRead_minor]

abbrev rToBoundary := cutFrom (inclusion k) (axis k p) (rRead k)
abbrev sToBoundary := cutFrom (inclusion k) (axis k p) (sRead k)

theorem rToBoundary_kernel :
    RingHom.ker (rToBoundary k) = Ideal.span {Grassmannian.plucker (qModel k) s} := by
  rw [rToBoundary,cutFrom_kernel]
  change Ideal.span {rRead k (ratio (inclusion k) r p)} = _
  rw [rRead_minor k opposite_ps.symm]

theorem sToBoundary_kernel :
    RingHom.ker (sToBoundary k) = Ideal.span {Grassmannian.plucker (pModel k) s} := by
  rw [sToBoundary,cutFrom_kernel]
  change Ideal.span {sRead k (ratio (inclusion k) s p)} = _
  rw [sRead_minor k opposite_ps.symm]

theorem r_s_regular [CharZero k] :
    ratio (boundaryEmbedding k) r s ∈ nonZeroDivisors (BCell k r) := by
  letI := q_domain k
  letI : IsDomain (QRing k) := (qRead k).symm.toMulEquiv.isDomain _
  have nd : ¬ qX k 2 ∣ Grassmannian.plucker (qModel k) s := by
    intro h
    have mem : Grassmannian.plucker (qModel k) s ∈ RingHom.ker (bEval k) := by
      rw [bEval_kernel,Ideal.mem_span_singleton]
      exact h
    apply bModel_sample k 2
    change Grassmannian.plucker (bModel k) s = 0
    rw [← bEval_frame, Grassmannian.plucker_map]
    exact RingHom.mem_ker.mp mem
  have val : rToBoundary k (qX k 2) = ratio (boundaryEmbedding k) r s := by
    have h := cutFrom_ratio (inclusion k) (axis k p) (rRead k) s
    rw [rRead_minor k opposite_ps,qModel,p_minor_qFrame] at h
    exact h
  rw [← val]
  exact regular_mod_boundary _ (cutFrom_surjective _ _ (rRead k))
    (rToBoundary_kernel k) (qX_prime k) nd

theorem s_regular_coordinate [CharZero k] :
    sToBoundary k (pX k 1) ∈ nonZeroDivisors (BCell k s) := by
  have nd : ¬ pX k 1 ∣ Grassmannian.plucker (pModel k) s := by
    rintro ⟨t,ht⟩
    let φ : PRing k →+* k := eval (fun i => ![1,0,1] i.down)
    have hm : (pModel k).map φ = pFrame (1 : k) 0 1 := by
      rw [pModel,pFrame_map]
      simp only [pX,φ,eval_X]
      rfl
    have hz : φ (pX k 1) = 0 := by simp [φ,pX]
    have h : Grassmannian.plucker (pFrame (1 : k) 0 1) s = 0 := by
      rw [← hm,Grassmannian.plucker_map,ht,map_mul,hz,zero_mul]
    rw [← minorAt_column] at h
    change minorAt _ 4 5 6 = 0 at h
    norm_num [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame] at h
  exact regular_mod_boundary _ (cutFrom_surjective _ _ (sRead k))
    (sToBoundary_kernel k) MvPolynomial.X_prime nd

def nearColumn : Column := ⟨![0,2,3],by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩
def farColumn : Column := ⟨![3,4,6],by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩

theorem opposite_near_far : opposite nearColumn farColumn := by intro j; fin_cases j <;> rfl

theorem near_minor {A : Type u} [CommRing A] (b v w : A) :
    Grassmannian.plucker (pFrame b v w) nearColumn = -v := by
  rw [← minorAt_column]
  change minorAt _ 0 2 3 = -v
  simp [minorAt,Matrix.det_fin_three,Matrix.submatrix_apply,pFrame]

theorem far_value : ratio (boundaryEmbedding k) s farColumn = -sToBoundary k (pX k 1) := by
  have h := cutFrom_ratio (inclusion k) (axis k p) (sRead k) farColumn
  rw [sRead_minor k opposite_near_far,pModel,near_minor,map_neg] at h
  exact h.symm

/-- On the last boundary chart, vanishing of q forces the reflected free
coordinate to vanish at every prime. Its regularity then gives regularity of q. -/
theorem s_q_regular [CharZero k] :
    ratio (boundaryEmbedding k) s q ∈ nonZeroDivisors (BCell k s) := by
  apply regular_from_vanishing (s_regular_coordinate k)
  intro P prime hq
  letI : P.IsPrime := prime
  let j := boundaryEmbedding k
  have base : familyIdeal (net k) ≤ j.ker := le_sup_left.trans (boundary_ker k).ge
  have cut : rowIdeal (axis k p) ≤ j.ker := le_sup_right.trans (boundary_ker k).ge
  obtain ⟨f,hf⟩ := frame_restrict j base s
  let φ := algebraMap (BCell k s) P.ResidueField
  let ψ := φ.comp f
  let M := (taut k s).map ψ
  letI : CharZero P.ResidueField := charZero_of_injective_ringHom (ψ.comp (coefficient k s)).injective
  have val (v : Column) : Grassmannian.plucker M v = φ (ratio j s v) := by
    rw [show M = (taut k s).map ψ from rfl,Grassmannian.plucker_map]
    exact congrArg φ (hf v)
  have hp : ratio j s p = 0 := form_zero j (axis k p) cut s
  have zero : Grassmannian.plucker M farColumn = 0 := by
    rw [← minorAt_column]
    exact boundary_minor_zero ⟨s,((taut_normalized k s).map ψ).self_minor.trans_ne one_ne_zero⟩
      ((taut_conditions k s).map ψ) (by rw [val,hp,map_zero])
      ((val q).trans (Ideal.algebraMap_residueField_eq_zero.mpr hq))
      3 4 6 (by decide) (by decide) (by decide) (by decide)
  rw [val] at zero
  change φ (ratio (boundaryEmbedding k) s farColumn) = 0 at zero
  rw [far_value,map_neg,neg_eq_zero] at zero
  exact Ideal.algebraMap_residueField_eq_zero.mp zero

theorem boundary_integral [CharZero k] : IsIntegral (boundary k).subscheme := by
  obtain ⟨x,hx⟩ := boundary_point k
  have ds := domain_from_cell (boundaryEmbedding k) s q (boundary_q_domain k) x
    ⟨hx 2,hx 0⟩ (s_q_regular k)
  have dr := domain_from_cell (boundaryEmbedding k) r s ds x ⟨hx 1,hx 2⟩ (r_s_regular k)
  refine PanelB.Plucker.integral_of_common_charts
    (fun i : Fin 3 => cell (boundaryEmbedding k) (pivot i.succ)) (boundary_cover k) ?_ x hx
  intro i
  have dom : IsDomain (BCell k (pivot i.succ)) := by
    fin_cases i
    · exact boundary_q_domain k
    · exact dr
    · exact ds
  letI := dom
  exact IsIntegral.of_isIso
    (isAffineOpen_subschemeChart (boundaryEmbedding k) (position (pivot i.succ))).isoSpec.inv

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
