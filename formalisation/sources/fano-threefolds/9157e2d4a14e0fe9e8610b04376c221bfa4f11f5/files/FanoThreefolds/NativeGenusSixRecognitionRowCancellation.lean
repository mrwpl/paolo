import FanoThreefolds.NativeGenusSixRecognitionMinorsBasis
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Algebra.MvPolynomial.Funext

/-! The two scalar corrections vanish. An eigenvector of the row pencil
determines their ratio. Restricting the shifted operator to its image
then gives the transverse direction needed when the eigenvalue repeats. -/

open Module MvPolynomial
open scoped Pointwise

universe u
namespace FanoThreefolds.PanelE.GenusSixRecognition.Ternary
variable {k : Type u} [Field k]
  {W : Submodule k (PlaneRing k)} {A B D : Ternary k} {Q : PlaneRing k} {c d : k}

private theorem diff_linear (p h : Directions k) {F : PlaneRing k} (lin : F ∈ Forms k 1) :
    ∑ j : Fin 3, h j * aeval p (pderiv j F) = aeval h F := by
  unfold Forms at lin
  rw [homogeneousSubmodule_one_eq_span_X] at lin
  refine Submodule.span_induction (p := fun F _ =>
    ∑ j : Fin 3, h j * aeval p (pderiv j F) = aeval h F) ?_ ?_ ?_ ?_ lin
  · rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [Fin.sum_univ_three,pderiv_X,Pi.single_apply]
  · simp
  · intro f g _ _ hf hg
    simp only [map_add,mul_add,Finset.sum_add_distrib,hf,hg]
  · intro r f _ hf
    rw [map_smul,← hf,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ds : pderiv j (r • f) = r • pderiv j f :=
      map_smul (pderiv (R := k) j).toLinearMap r f
    rw [ds,map_smul,mul_smul_comm]

/-- At a zero of a linear row, differentiating its relation with D
annihilates the image of the whole row under evaluation. -/
private theorem transverse (p h : Directions k) (lin : ∀ i, A i ∈ Forms k 1)
    (zero : ∀ i, aeval p (A i) = 0) (rel : ∑ i, A i * D i = 0) :
    ∑ i, aeval h (A i) * aeval p (D i) = 0 := by
  have test (j : Fin 3) : (∑ i, aeval p (pderiv j (A i)) * aeval p (D i)) = 0 := by
    have e := congrArg (fun F : PlaneRing k => aeval p (pderiv j F)) rel
    simpa only [map_sum,pderiv_mul,map_add,map_mul,zero,zero_mul,add_zero,map_zero] using e
  have expand (i) := diff_linear p h (lin i)
  simp_rw [← expand,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,test,mul_zero,Finset.sum_const_zero]

private theorem row_value (rel : ∑ i, A i * D i = c • Q^2) (p : Directions k) :
    ∑ i, aeval p (A i) * aeval p (D i) = c * (aeval p Q)^2 := by
  simpa only [map_sum,map_mul,map_smul,smul_eq_mul,map_pow] using congrArg (aeval p) rel

private theorem minor_zero (p : Directions k) {t : k}
    (dep : ∀ i, aeval p (B i) = t * aeval p (A i)) (i : Fin 3) :
    aeval p (signedMinors A B i) = 0 := by
  have van (j r : Fin 3) : aeval p (A j * B r - A r * B j) = 0 := by
    rw [map_sub,map_mul,map_mul,dep r,dep j]
    ring
  fin_cases i
  · exact van 1 2
  · exact van 2 0
  · exact van 0 1

private theorem compare_rows (a : ∑ i, A i * D i = c • Q^2) (b : ∑ i, B i * D i = d • Q^2)
    (good : ∀ p : Directions k, p ≠ 0 →
      (∀ i, aeval p (signedMinors A B i) = 0) → aeval p Q ≠ 0)
    (p : Directions k) (np : p ≠ 0) {t : k}
    (dep : ∀ i, aeval p (B i) = t * aeval p (A i)) : d = t * c := by
  have nq := good p np (minor_zero p dep)
  apply mul_right_cancel₀ (pow_ne_zero 2 nq)
  rw [← row_value b p,mul_assoc,← row_value a p,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [dep i,mul_assoc]

private theorem frame_map (lin : ∀ i, A i ∈ Forms k 1) (lin' : ∀ i, B i ∈ Forms k 1)
    (full : supportSpace A = Forms k 1) :
    ∃ T : Module.End k (Directions k), ∀ p i, aeval (T p) (A i) = aeval p (B i) := by
  let L : Module.End k (Directions k) := LinearMap.pi fun i => evalLine ⟨A i,lin i⟩
  let M : Module.End k (Directions k) := LinearMap.pi fun i => evalLine ⟨B i,lin' i⟩
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro p hp
    have h : L p = 0 := hp
    have van : Forms k 1 ≤ LinearMap.ker (aeval (R := k) p).toLinearMap := by
      rw [← full,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact congrFun h i
    change p = 0
    funext i
    exact (aeval_X (R := k) p i).symm.trans (van (isHomogeneous_X k i))
  let e := LinearEquiv.ofBijective L ⟨inj,LinearMap.surjective_of_injective inj⟩
  exact ⟨e.symm.toLinearMap.comp M,fun p i => congrFun (e.apply_symm_apply (M p)) i⟩

private theorem eigen_read {T : Module.End k (Directions k)} {p : Directions k} {t : k}
    (lin : ∀ i, A i ∈ Forms k 1) (ev : ∀ p i, aeval (T p) (A i) = aeval p (B i))
    (e : T p = t • p) (i : Fin 3) : aeval p (B i) = t * aeval p (A i) := by
  rw [← ev p i,e,linear_smul p t (lin i)]

variable [IsAlgClosed k]

private theorem eigen_in_image (T : Module.End k (Directions k)) (ne : T ≠ 0) :
    ∃ (p h : Directions k) (t : k), p ≠ 0 ∧ T h = p ∧ T p = t • p := by
  have witness : ∃ z, T z ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  obtain ⟨z,hz⟩ := witness
  let R := LinearMap.range T
  letI : Nontrivial R :=
    ⟨⟨⟨T z,LinearMap.mem_range_self T z⟩,0,fun h => hz (congrArg Subtype.val h)⟩⟩
  let F : Module.End k R := T.rangeRestrict.comp R.subtype
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue F
  obtain ⟨p,hp⟩ := ht.exists_hasEigenvector
  obtain ⟨h,hh⟩ := p.property
  exact ⟨p.val,h,t,fun zero => hp.2 (Subtype.ext zero),hh,congrArg Subtype.val hp.apply_eq_smul⟩

variable [CharZero k]

set_option maxHeartbeats 600000 in
private theorem full_cancellation (rows : MinorRows W A B) (full : supportSpace A = Forms k 1)
    (a : ∑ i, A i * D i = c • Q^2) (b : ∑ i, B i * D i = d • Q^2)
    (good : ∀ p : Directions k, p ≠ 0 →
      (∀ i, aeval p (signedMinors A B i) = 0) → aeval p Q ≠ 0) : c = 0 ∧ d = 0 := by
  obtain ⟨T,ev⟩ := frame_map rows.left rows.right full
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue T
  obtain ⟨z,hz⟩ := hr.exists_hasEigenvector
  have ratio := compare_rows a b good z hz.2 (eigen_read rows.left ev hz.apply_eq_smul)
  by_cases hc : c = 0
  · exact ⟨hc,by rw [ratio,hc,mul_zero]⟩
  exfalso
  let N : Module.End k (Directions k) := T - r • LinearMap.id
  have ne : N ≠ 0 := by
    intro zero
    apply rows.independent.ne_zero 0
    apply MvPolynomial.funext
    intro p
    have e : T p = r • p := sub_eq_zero.mp (show N p = 0 by rw [zero,LinearMap.zero_apply])
    exact (minor_zero p (eigen_read rows.left ev e) 0).trans (map_zero (eval p)).symm
  obtain ⟨p,h,t,np,pre,eigen⟩ := eigen_in_image N ne
  have ee : T p = (t + r) • p := by
    rw [add_smul]
    exact sub_eq_iff_eq_add.mp (show T p - r • p = t • p from eigen)
  have read := eigen_read rows.left ev ee
  have nq := good p np (minor_zero p read)
  have ratio' := compare_rows a b good p np read
  have et : t + r = r := mul_right_cancel₀ hc (ratio'.symm.trans ratio)
  have zt : t = 0 := add_right_cancel (et.trans (zero_add r).symm)
  have zero : N p = 0 := by rw [eigen,zt,zero_smul]
  let C : Ternary k := B - r • A
  have linear (i) : C i ∈ Forms k 1 :=
    (Forms k 1).sub_mem (rows.right i) ((Forms k 1).smul_mem _ (rows.left i))
  have shifted (q : Directions k) (i : Fin 3) : aeval q (C i) = aeval (N q) (A i) := by
    change aeval q (B i - r • A i) = _
    rw [map_sub,map_smul,← ev q i]
    let L := evalLine (⟨A i,rows.left i⟩ : Forms k 1)
    change L (T q) - r • L q = L (T q - r • q)
    rw [map_sub,map_smul]
  have orth : ∑ i, C i * D i = 0 := by
    simp only [C,Pi.sub_apply,Pi.smul_apply,sub_mul,smul_mul_assoc,Finset.sum_sub_distrib,
      ← Finset.smul_sum,a,b,ratio,smul_smul,sub_self]
  have vanish (i) : aeval p (C i) = 0 := by
    rw [shifted,zero]
    exact map_zero (evalLine (⟨A i,rows.left i⟩ : Forms k 1))
  have atP := transverse p h linear vanish orth
  simp_rw [shifted,pre] at atP
  exact (mul_ne_zero hc (pow_ne_zero 2 nq)) ((row_value a p).symm.trans atP)

theorem cancellation (rows : MinorRows W A B)
    (a : ∑ i, A i * D i = c • Q^2) (b : ∑ i, B i * D i = d • Q^2)
    (good : ∀ p : Directions k, p ≠ 0 →
      (∀ i, aeval p (signedMinors A B i) = 0) → aeval p Q ≠ 0)
    (pos : supportSpace A = Forms k 1 ∨
      ∃ p : Directions k, p ≠ 0 ∧ (∀ i, aeval p (A i) = 0) ∧ (∀ i, aeval p (B i) = 0) ∧
        aeval p Q ≠ 0) : c = 0 ∧ d = 0 := by
  rcases pos with full | ⟨p,_,va,vb,nq⟩
  · exact full_cancellation rows full a b good
  · have ac := row_value a p
    have bc := row_value b p
    simp only [va,vb,zero_mul,Finset.sum_const_zero] at ac bc
    exact ⟨(mul_eq_zero.mp ac.symm).resolve_right (pow_ne_zero 2 nq),
      (mul_eq_zero.mp bc.symm).resolve_right (pow_ne_zero 2 nq)⟩

end FanoThreefolds.PanelE.GenusSixRecognition.Ternary
