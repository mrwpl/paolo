import FanoThreefolds.NativeGenusTwelveConstructionReferenceBoundaryPlane

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
universe u
namespace FanoThreefolds.PanelE.GenusTwelve.Reference
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [Field k]

abbrev curve := divisor (boundaryEmbedding k) (axis k r)
abbrev curveEmbedding := cutMap (boundaryEmbedding k) (axis k r)
abbrev CurveRing := Γ((curve k).subscheme,cell (curveEmbedding k) q)
abbrev curveMap : BRing k →+* CurveRing k :=
  cutFrom (boundaryEmbedding k) (axis k r) (bRead k)
abbrev curveEquation := rValue (bX k 0) (bX k 1)
abbrev curveResidual := residual (bX k 0) (bX k 1)
abbrev lastRow := axis k s - axis k q

theorem curveMap_surjective : Function.Surjective (curveMap k) :=
  cutFrom_surjective _ _ (bRead k)

theorem curveMap_kernel : RingHom.ker (curveMap k) = Ideal.span {curveEquation k} := by
  rw [curveMap,cutFrom_kernel]
  change Ideal.span {bRead k (ratio (boundaryEmbedding k) q r)} = _
  rw [bRead_minor,bModel,r_minor_boundary]

theorem curveMap_zero : curveMap k (curveEquation k) = 0 := by
  apply RingHom.mem_ker.mp
  rw [curveMap_kernel]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem curveMap_minor (v : Column) :
    curveMap k (Grassmannian.plucker (bModel k) v) = ratio (curveEmbedding k) q v := by
  rw [← bRead_minor]
  exact cutFrom_ratio _ _ _ _

theorem curveMap_residual :
    curveMap k (curveResidual k) = readForm (curveEmbedding k) (lastRow k) q := by
  have hq : Grassmannian.plucker (bModel k) q = 1 := q_minor_qFrame _ _ _ _
  have h : readForm (curveEmbedding k) (lastRow k) q =
      ratio (curveEmbedding k) q s - ratio (curveEmbedding k) q q := by
    change chartPresentation _ _ (dehomCoeff _ _ (X (position s) - X (position q))) = _
    rw [map_sub,map_sub] <;> rfl
  rw [h,← curveMap_minor,← curveMap_minor,hq,bModel,s_minor_boundary]
  change curveMap k (curveResidual k) =
    curveMap k (1 + curveResidual k - bX k 0 * curveEquation k) - curveMap k 1
  rw [map_sub,map_add,map_mul,curveMap_zero]
  ring

/-- Reflect d about a multiple of v⁵. This makes each factor of the curve
equation the image of the prime coordinate d. -/
def curveFactor (a : k) := C a * bX k 0 ^ 5 - bX k 1
def reflectD (a : k) : BRing k →+* BRing k :=
  eval₂Hom C (fun i => ![bX k 0,curveFactor k a] i.down)

theorem reflectD_X (a : k) (i : Fin 2) :
    reflectD k a (bX k i) = ![bX k 0,curveFactor k a] i := by
  rw [reflectD,bX,eval₂Hom_X']

theorem reflectD_involutive (a : k) :
    (reflectD k a).comp (reflectD k a) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [reflectD]
  · rintro ⟨i⟩
    change reflectD k a (reflectD k a (bX k i)) = bX k i
    rw [reflectD_X]
    fin_cases i
    · exact reflectD_X k a 0
    · change reflectD k a (C a * bX k 0 ^ 5 - bX k 1) = bX k 1
      have hc : reflectD k a (C a) = C a := by rw [reflectD,eval₂Hom_C]
      have hv : reflectD k a (bX k 0) = bX k 0 := reflectD_X k a 0
      have hd : reflectD k a (bX k 1) = curveFactor k a := reflectD_X k a 1
      rw [map_sub,map_mul,map_pow,hc,hv,hd,curveFactor]
      ring

theorem curveFactor_prime (a : k) : Prime (curveFactor k a) := by
  let e := RingEquiv.ofRingHom (reflectD k a) (reflectD k a)
    (reflectD_involutive k a) (reflectD_involutive k a)
  have he : e (bX k 1) = curveFactor k a := reflectD_X k a 1
  rw [← he]
  exact (MulEquiv.prime_iff e).mpr MvPolynomial.X_prime

theorem curveFactor_nondiv (a : k) : ¬ curveFactor k a ∣ curveResidual k := by
  rintro ⟨z,hz⟩
  let φ : BRing k →+* k := eval (fun _ => 0)
  have hf : φ (curveFactor k a) = 0 := by simp [φ,curveFactor,bX]
  have hg : φ (curveResidual k) = -1 := by simp [φ,curveResidual,residual,bX]
  rw [hz,map_mul,hf,zero_mul] at hg
  exact neg_ne_zero.mpr one_ne_zero hg.symm

theorem curveFactor_cancel (a : k) {t : BRing k} (h : curveFactor k a ∣ curveResidual k * t) :
    curveFactor k a ∣ t :=
  ((curveFactor_prime k a).dvd_or_dvd h).resolve_left (curveFactor_nondiv k a)

/-- The last equation is a non-zero-divisor even on the reducible curve.
The argument also works when its two factors happen to coincide. -/
theorem residual_cancel [IsAlgClosed k] (t : BRing k)
    (h : curveEquation k ∣ curveResidual k * t) : curveEquation k ∣ t := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (68 : k) zero_lt_two
  let x := 10 + a
  let y := 10 - a
  have hC : (C a : BRing k) ^ 2 = 68 := by rw [← map_pow,ha,map_ofNat]
  have factor : curveEquation k = curveFactor k x * curveFactor k y := by
    unfold curveEquation rValue curveFactor x y
    rw [map_add,map_sub,map_ofNat]
    linear_combination (bX k 0)^10 * hC
  rw [factor] at h ⊢
  obtain ⟨z,hz⟩ := h
  obtain ⟨b,hb⟩ := curveFactor_cancel k x
    (t := t) ⟨curveFactor k y * z,hz.trans (mul_assoc _ _ _)⟩
  have hz' : curveResidual k * b = curveFactor k y * z := by
    rw [hb,mul_left_comm,mul_assoc] at hz
    exact mul_left_cancel₀ (curveFactor_prime k x).ne_zero hz
  obtain ⟨c,hc⟩ := curveFactor_cancel k y (t := b) ⟨z,hz'⟩
  exact ⟨c,by rw [hb,hc,mul_assoc]⟩

theorem last_regular_on_q [IsAlgClosed k] :
    readForm (curveEmbedding k) (lastRow k) q ∈ nonZeroDivisors (CurveRing k) := by
  rw [← curveMap_residual]
  apply mem_nonZeroDivisors_iff_left.mpr
  intro z hz
  obtain ⟨t,rfl⟩ := curveMap_surjective k z
  have h : curveResidual k * t ∈ RingHom.ker (curveMap k) :=
    RingHom.mem_ker.mpr ((map_mul _ _ _).trans hz)
  apply RingHom.mem_ker.mp
  rw [curveMap_kernel,Ideal.mem_span_singleton] at h ⊢
  exact residual_cancel k t h

end
end FanoThreefolds.PanelE.GenusTwelve.Reference
