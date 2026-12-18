import FanoThreefolds.NativeGenusNineRecognitionInverseCofactor
import FanoThreefolds.LowGenusQuadricRemainder

open Module MvPolynomial Matrix
universe u v
namespace FanoThreefolds.PanelE.GenusNineRecognition.Sym
open GenusNine.Transversal (slot)

variable {k : Type u} [Field k] {D : Type v} [CommRing D] [IsDomain D]

private theorem prime_line (p : PlaneRing k) (hp : IsHomogeneous p 1) (nonzero : p ≠ 0) :
    Prime p := by
  have degree := hp.totalDegree nonzero
  apply Irreducible.prime
  refine ⟨fun u => ?_, ?_⟩
  · have h := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp u).2
    omega
  intro a b eq
  have nz : a * b ≠ 0 := eq ▸ nonzero
  have na := left_ne_zero_of_mul nz
  have nb := right_ne_zero_of_mul nz
  have sum : a.totalDegree + b.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain na nb,← eq,degree]
  have unit {c : PlaneRing k} (ne : c ≠ 0) (d : c.totalDegree = 0) : IsUnit c := by
    have constant := totalDegree_eq_zero_iff_eq_C.mp d
    have h : c.coeff 0 ≠ 0 := fun z => ne (constant.trans (by simp [z]))
    have u : IsUnit (C (c.coeff 0) : PlaneRing k) := (isUnit_iff_ne_zero.mpr h).map C
    exact (congrArg IsUnit constant).mpr u
  by_cases ca : a.totalDegree = 0
  · exact Or.inl (unit na ca)
  exact Or.inr (unit nb (by omega))

private theorem linear_multiple (p q : PlaneRing k) (hp : IsHomogeneous p 1)
    (hq : IsHomogeneous q 1) (nz : p ≠ 0) (dvd : p ∣ q*q) : ∃ a : k, q = C a * p := by
  by_cases z : q = 0
  · exact ⟨0,by rw [z,map_zero,zero_mul]⟩
  obtain ⟨t,ht⟩ := or_self_iff.mp ((prime_line p hp nz).dvd_or_dvd dvd)
  have nt : t ≠ 0 := right_ne_zero_of_mul (ht ▸ z : p*t ≠ 0)
  have rank := hq.totalDegree z
  rw [ht,totalDegree_mul_of_isDomain nz nt,hp.totalDegree nz] at rank
  exact ⟨t.coeff 0, ht.trans ((mul_comm _ _).trans
    (congrArg (· * p) (totalDegree_eq_zero_iff_eq_C.mp (by omega))))⟩

theorem pivot_kernel (b : Six D) (nb : cof b ≠ 0) :
    ∃ i : Fin 3, ∀ x : Vec D, mat b *ᵥ x = 0 → x i = 0 → x = 0 := by
  by_cases h : cubic b = 0
  · obtain ⟨i,hi⟩ : ∃ i, mat (cof b) i i ≠ 0 := by
      by_contra! zero
      apply nb
      apply mat_inj
      rw [mat_zero]
      ext i j
      have eq := square_row (cof b) (by rw [cof_cof,h,zero_smul]) i
      rw [zero i,zero_smul] at eq
      have zz := congrArg (fun v => mat v j j) eq.symm
      change mat (sq (mat (cof b) i)) j j = (0 : D) at zz
      rw [mat_sq] at zz
      exact or_self_iff.mp (mul_eq_zero.mp zz)
    refine ⟨i,fun x hit hx => ?_⟩
    funext j
    have e := kernel_square b x hit i j
    rw [hx,zero_pow (by decide : 2 ≠ 0),mul_zero] at e
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left hi)
  refine ⟨0,fun x hit _ => ?_⟩
  have e := congrArg (fun v => mat (cof b) *ᵥ v) hit
  change mat (cof b) *ᵥ (mat b *ᵥ x) = mat (cof b) *ᵥ 0 at e
  rw [mulVec_mulVec,cof_mul,smul_mulVec,one_mulVec,mulVec_zero] at e
  funext i
  exact (mul_eq_zero.mp (show cubic b * x i = 0 from congrFun e i)).resolve_left h

private theorem independent_kernel (b : Six (PlaneRing k)) (ind : LinearIndependent k b)
    (p : PlaneRing k) (nz : p ≠ 0) (c : Vec k)
    (hit : mat b *ᵥ (fun j => C (c j) * p) = 0) : c = 0 := by
  have e := congrFun hit 0
  change (∑ j : Fin 3, mat b 0 j * (C (c j) * p)) = 0 at e
  simp only [← mul_assoc,← Finset.sum_mul] at e
  have z := (mul_eq_zero.mp e).resolve_right nz
  let a : Six k := ![c 0,c 1,c 2,0,0,0]
  have rel : ∑ i, a i • b i = 0 := by
    simpa [a,Algebra.smul_def,MvPolynomial.algebraMap_eq,mat_apply,slot,Fin.sum_univ_succ,
      mul_comm] using z
  have zero := Fintype.linearIndependent_iff.mp ind a rel
  funext i
  fin_cases i
  · exact zero 0
  · exact zero 1
  · exact zero 2

theorem constant_kernel (b l : Six (PlaneRing k)) (ind : LinearIndependent k b)
    (deg : ∀ i, IsHomogeneous (l i) 0) (zero : mat b * mat l = 0) : l = 0 := by
  apply mat_inj
  rw [mat_zero]
  apply Matrix.ext
  intro i j
  let c := fun t => (mat l t j).coeff 0
  have read (t) : mat l t j = C (c t) * 1 := by
    rw [mul_one]
    exact totalDegree_eq_zero_iff_eq_C.mp
      (Nat.eq_zero_of_le_zero (deg (slot t j)).totalDegree_le)
  have hit : mat b *ᵥ (fun t => C (c t) * 1) = 0 := by
    rw [← show (fun t => mat l t j) = (fun t => C (c t) * 1) from funext read]
    exact funext fun t => congrFun (congrFun zero t) j
  have z := independent_kernel b ind 1 one_ne_zero c hit
  exact (read i).trans (by rw [z]; simp)

/-- A symmetric matrix of linear forms cannot annihilate this complete
quadratic matrix on the right. A kernel pivot forces its column entries
to be multiples of the same linear polynomial. -/
theorem leading_kernel (b l : Six (PlaneRing k)) (ind : LinearIndependent k b)
    (nb : cof b ≠ 0) (deg : ∀ i, IsHomogeneous (l i) 1) (zero : mat b * mat l = 0) :
    l = 0 := by
  obtain ⟨i,kill⟩ := pivot_kernel b nb
  let v : Fin 3 → Vec (PlaneRing k) := fun j t => mat l t j
  have hv (j) : mat b *ᵥ v j = 0 := funext fun t => congrFun (congrFun zero t) j
  let p := v i i
  have sqr (j) : v i j * v i j = p * v j j := by
    have eq : v j i • v i - p • v j = 0 := by
      apply kill
      · rw [mulVec_sub,mulVec_smul,mulVec_smul,hv,hv,smul_zero,smul_zero,sub_zero]
      · change v j i * p - p * v j i = 0
        exact sub_eq_zero.mpr (mul_comm _ _)
    have symm : v j i = v i j := congrFun (congrFun (symmetric l) j) i
    exact (congrArg (· * v i j) symm.symm).trans (sub_eq_zero.mp (congrFun eq j))
  have zp : p = 0 := by
    by_contra nz
    choose c hc using fun j => linear_multiple p (v i j) (deg (slot i i))
      (deg (slot j i)) nz ⟨v j j,sqr j⟩
    have vec : v i = (fun j => C (c j) * p) := funext hc
    have hit := hv i
    rw [vec] at hit
    have h := independent_kernel b ind p nz c hit
    exact nz ((hc i).trans (by rw [h]; simp))
  apply mat_inj
  rw [mat_zero]
  apply Matrix.ext
  intro t j
  have van : v i j = 0 := by
    have e := sqr j
    rw [zp,zero_mul] at e
    exact or_self_iff.mp (mul_eq_zero.mp e)
  have vi : v j i = v i j := congrFun (congrFun (symmetric l) j) i
  exact congrFun (kill _ (hv j) (vi.trans van)) t

end FanoThreefolds.PanelE.GenusNineRecognition.Sym
