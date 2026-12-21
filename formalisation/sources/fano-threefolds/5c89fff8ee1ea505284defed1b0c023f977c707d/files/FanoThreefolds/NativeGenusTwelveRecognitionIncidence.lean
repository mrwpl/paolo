import FanoThreefolds.NativeGenusTwelveExistenceFamilyOpen

open AlgebraicGeometry CategoryTheory MvPolynomial Stacks.ProjectiveChart
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading)
open FanoThreefolds.PanelE.GenusSeven.Spinor (affine_point_of_nonzero_sections)
universe u v
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.Incidence
noncomputable section
open GenusTwelve GenusTwelve.Existence
open GenusTwelve.Reference (Normalized elementary rowPair_elementary rowPair_add wedgeEntry)
attribute [local instance] MvPolynomial.gradedAlgebra

section Projection

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

private theorem pair_smul (t : R) (B : Form R) (M : GenusTwelve.Frame R) (a b : Fin 3) :
    rowPair (t • B) M a b = t * rowPair B M a b := by
  unfold rowPair
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases h : p.1 < p.2 <;> simp [h,smul_eq_mul,mul_assoc]

private theorem pair_elementary (M : GenusTwelve.Frame R) (a b : Fin 3) (i j : Fin 7)
    (h : i ≠ j) : rowPair (elementary R i j) M a b = wedgeEntry M a b i j := by
  rcases lt_or_gt_of_ne h with lt|gt
  · exact rowPair_elementary M a b i j lt
  have neg : elementary R i j = (-1 : R) • elementary R j i := by
    ext x y
    simp [elementary,smul_eq_mul]
  rw [neg,pair_smul,rowPair_elementary M a b j i gt,neg_one_mul]
  exact neg_sub _ _

/-- Subtract precisely the three entries detected by evaluation on the pivot rows. -/
private def adjust (q : Column) (M : GenusTwelve.Frame R) (B : Form R) : Form R :=
  B + (-rowPair B M 0 1) • elementary R (q 0) (q 1)
    + (-rowPair B M 0 2) • elementary R (q 0) (q 2)
    + (-rowPair B M 1 2) • elementary R (q 1) (q 2)

private theorem adjusted (q : Column) (M : GenusTwelve.Frame R) (h : Normalized M q)
    (B : Form R) :
    rowPair (adjust q M B) M 0 1 = 0 ∧ rowPair (adjust q M B) M 0 2 = 0 ∧
    rowPair (adjust q M B) M 1 2 = 0 := by
  have h01 : q 0 ≠ q 1 := q.injective.ne (by decide)
  have h02 : q 0 ≠ q 2 := q.injective.ne (by decide)
  have h12 : q 1 ≠ q 2 := q.injective.ne (by decide)
  unfold Normalized at h
  simp only [adjust,rowPair_add,pair_smul,pair_elementary M _ _ _ _ h01,
    pair_elementary M _ _ _ _ h02,pair_elementary M _ _ _ _ h12,wedgeEntry,h]
  norm_num

private theorem adjusted_map (q : Column) (M : GenusTwelve.Frame R) (B : Form R)
    (π : R →+* S) (h01 : π (rowPair B M 0 1) = 0) (h02 : π (rowPair B M 0 2) = 0)
    (h12 : π (rowPair B M 1 2) = 0) (i j : Fin 7) :
    π (adjust q M B i j) = π (B i j) := by
  simp only [adjust,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul,
    map_neg,h01,h02,h12,neg_zero,zero_mul,add_zero]

private theorem pair_upper (M : GenusTwelve.Frame R) (B D : Form R)
    (h : ∀ i j, i < j → B i j = D i j) (a b : Fin 3) :
    rowPair B M a b = rowPair D M a b := by
  unfold rowPair
  refine Finset.sum_congr rfl ?_
  intro p _
  by_cases l : p.1 < p.2
  · rw [if_pos l,if_pos l,h _ _ l]
  · rw [if_neg l,if_neg l]

end Projection

variable (k : Type u) [Field k] (q : Column)

private abbrev Base := MvPolynomial Index k
private abbrev P := Polys (Base k) q
private abbrev M := universalFrame (Base k) q
private abbrev B : Net (P k q) := mapNet C (universal k)
private abbrev I := Ideal.span (Set.range (equations (universal k) q))
private abbrev π := Ideal.Quotient.mk (I k q)

private def entries (s : Index) : P k q :=
  adjust q (M k q) (B k q s.1) s.2.val.1 s.2.val.2

private def assign : Base k →+* P k q :=
  eval₂Hom ((C : Base k →+* P k q).comp C) (entries k q)

private def retract : P k q →+* P k q := eval₂Hom (assign k q) X

private theorem fixed_frame : (M k q).map (retract k q) = M k q := by
  unfold M universalFrame
  rw [← Grassmannian.chartMatrix_map]
  exact congrArg (Grassmannian.chartMatrix (k := 4) (n := 7) q)
    (funext fun j => eval₂Hom_X' _ _ j)

private theorem entry (t : Fin 3) (a b : Fin 7) (h : a < b) :
    B k q t a b = C (X (t,⟨(a,b),h⟩)) := by
  simp [B,mapNet,universal,netOf,h]

private theorem kills : I k q ≤ RingHom.ker (retract k q) := by
  have h (t : Fin 3) (i j : Fin 7) (ij : i < j) :
      (B k q t).map (retract k q) i j = adjust q (M k q) (B k q t) i j := by
    rw [Matrix.map_apply,entry _ _ _ _ _ ij,retract,eval₂Hom_C,assign,eval₂Hom_X']
    all_goals rfl
  have zero (t r : Fin 3) : retract k q (pairRows (B k q) (M k q) (t,r)) = 0 := by
    have e := pair_upper (M k q) _ _ (h t)
    have z := adjusted q (M k q) (Reference.homogeneous_frame q) (B k q t)
    fin_cases r
    · change retract k q (rowPair (B k q t) (M k q) 0 1) = 0
      rw [rowPair_map,fixed_frame,e]
      exact z.1
    · change retract k q (rowPair (B k q t) (M k q) 0 2) = 0
      rw [rowPair_map,fixed_frame,e]
      exact z.2.1
    · change retract k q (rowPair (B k q t) (M k q) 1 2) = 0
      rw [rowPair_map,fixed_frame,e]
      exact z.2.2
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let t : Fin 3 × Fin 3 := finProdFinEquiv.symm i
  exact zero t.1 t.2

private theorem quotient_pair (t r : Fin 3) : π k q (pairRows (B k q) (M k q) (t,r)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.subset_span
  refine ⟨finProdFinEquiv (t,r),?_⟩
  rw [equations,Function.comp_apply,Equiv.symm_apply_apply]

private theorem assigned (s : Index) : π k q (entries k q s) = π k q (C (X s)) := by
  obtain ⟨t,⟨⟨i,j⟩,ij⟩⟩ := s
  rw [← entry k q t i j ij]
  exact adjusted_map q (M k q) (B k q t) (π k q)
    (quotient_pair k q t 0) (quotient_pair k q t 1) (quotient_pair k q t 2) i j

private theorem retraction : (π k q).comp (retract k q) = π k q := by
  have coeff : (π k q).comp (assign k q) = (π k q).comp C := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,assign,eval₂Hom_C]
      rfl
    · intro s
      rw [RingHom.comp_apply,assign,eval₂Hom_X']
      exact assigned k q s
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,retract,eval₂Hom_C]
    exact DFunLike.congr_fun coeff a
  · intro j
    rw [RingHom.comp_apply,retract,eval₂Hom_X']

/-- The universal incidence ring on a pivot chart is a retract of a polynomial ring. -/
theorem chart_domain : IsDomain (equationAlgebra (universal k) q) := by
  let e := Ideal.Quotient.lift (I k q) (retract k q) (fun _ h => kills k q h)
  have split : Function.LeftInverse (π k q) e := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun (retraction k q) a
  exact Function.Injective.isDomain e split.injective

private def sample : GenusTwelve.Frame k :=
  Matrix.of fun i j => ![(1 : k),(j.val : k),(j.val : k)^2] i

private theorem sample_ne [CharZero k] : Grassmannian.plucker (sample k) q ≠ 0 := by
  let a : Fin 3 → k := fun i => ((q i).val : k)
  have diff (i j : Fin 3) (ij : i ≠ j) : a i - a j ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    exact ij (q.injective (Fin.ext (Nat.cast_injective (R := k) e)))
  have eq : Grassmannian.plucker (sample k) q =
      (a 1 - a 0) * (a 2 - a 0) * (a 2 - a 1) := by
    simp [Grassmannian.plucker,Matrix.det_fin_three,Matrix.submatrix_apply,sample,a]
    <;> ring
  exact eq.trans_ne (mul_ne_zero
    (mul_ne_zero (diff 1 0 (by decide)) (diff 2 0 (by decide))) (diff 2 1 (by decide)))

private theorem minor_ne [CharZero k] (r : Column) :
    π k q (Grassmannian.plucker (M k q) r) ≠ 0 := by
  intro h
  have hz : retract k q (Grassmannian.plucker (M k q) r) = 0 :=
    kills k q (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [← Grassmannian.plucker_map,fixed_frame] at hz
  let A := (sample k).submatrix id q
  let N := A⁻¹ * sample k
  have unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (sample_ne k q)
  have normal : N.submatrix id q = 1 :=
    (show N.submatrix id q = A⁻¹ * A from rfl).trans (A.nonsing_inv_mul unit)
  have pivot : Normalized N q :=
    fun a b => (congrFun (congrFun normal a) b).trans (Matrix.one_apply (i := a) (j := b))
  let φ : Base k →+* k := eval 0
  have vn : Grassmannian.plucker N r = 0 := by
    have e : (M k q).map (Reference.evalFrame q φ N) = N :=
      Reference.evalFrame_frame q φ N pivot
    rw [← e,Grassmannian.plucker_map,hz,map_zero]
  rw [show N = A⁻¹ * sample k from rfl,Grassmannian.plucker_mul] at vn
  exact (mul_ne_zero (A.isUnit_nonsing_inv_det unit).ne_zero (sample_ne k r)) vn

private theorem overlap {R : Type u} [CommRing R] {n : ℕ} {Z : Scheme.{u}}
    (j : Z ⟶ AlgebraicGeometry.Proj (polyGrading R n)) (a b : Fin (n+1)) :
    subschemeChart j a ⊓ subschemeChart j b =
      Z.basicOpen (chartPresentation j a (dehomCoeff R a (X b))) := by
  let G := polyGrading R n
  have hb₁ : X b ∈ G 1 := X_mem_degree_one R b
  have hb : X b ∈ G (1 • 1) := by simpa only [one_smul] using hb₁
  change _ = Z.basicOpen (j.app _ (sectionsChartEquiv R a (dehomCoeff R a (X b))))
  rw [← Scheme.preimage_basicOpen,sectionsChartEquiv_dehomCoeff R a 1 (X b) hb]
  calc
    _ = j ⁻¹ᵁ (Proj.basicOpen G (X a) ⊓ Proj.basicOpen G (X b)) :=
      (TopologicalSpace.Opens.ext (Set.preimage_inter)).symm
    _ = _ := congrArg (fun U => j ⁻¹ᵁ U)
      (Stacks.ProjChartBasicOpen.basicOpen_awayToSection_mk
        G (X_mem_degree_one R a) Nat.one_pos 1 (X b) hb).symm

private theorem sections_domain :
    IsDomain Γ(Family.total (universal k),Family.chart (universal k) q) := by
  letI := chart_domain k q
  exact (Family.chartEquiv (universal k) q).symm.toMulEquiv.isDomain _

private theorem common [CharZero k] :
    ∃ x : Family.total (universal k), ∀ r, x ∈ Family.chart (universal k) r := by
  let j := Family.embed (universal k)
  let c := Reference.p
  obtain ⟨x,hx⟩ := affine_point_of_nonzero_sections
    (isAffineOpen_subschemeChart j (position c)) (sections_domain k c)
  refine ⟨x,fun r => ?_⟩
  let p := dehomCoeff (Base k) (position c) (X (position r))
  have a : chartPresentation j (position c) p ≠ 0 := by
    have eq : Family.chartEquiv (universal k) c (quotientMap (universal k) c p) =
        chartPresentation j (position c) p :=
      suppliedChart_apply j (universal k) (familyIdeal (universal k)).ker_subschemeι c p
    rw [← eq,ne_eq,(Family.chartEquiv (universal k) c).map_eq_zero_iff]
    dsimp only [p,Base]
    rw [quotientMap_dehom_X]
    exact minor_ne k c r
  have hit := hx _ a
  dsimp only [p,Base] at hit
  rw [← overlap j (position c) (position r)] at hit
  exact hit.2

/-- All the affine incidence charts are integral and have a common point.
This holds for the full coefficient space, including degenerate nets. -/
theorem integral [CharZero k] : IsIntegral (Family.total (universal k)) := by
  obtain ⟨x,hx⟩ := common k
  let j := Family.embed (universal k)
  refine PanelB.Plucker.integral_of_common_charts
    (Family.chart (universal k)) (chart_cover j) ?_ x hx
  intro i
  letI := sections_domain k i
  exact IsIntegral.of_isIso (isAffineOpen_subschemeChart j (position i)).isoSpec.inv

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.Incidence
