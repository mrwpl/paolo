import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import FanoThreefolds.PanelBPluckerFrame
import Mathlib.LinearAlgebra.Matrix.ToLin
import StacksFrontier.Cotangent.IdealTensorSquare
import Mathlib.Algebra.MvPolynomial.Division

section
open Module
universe u v w
namespace FanoThreefolds.PanelB

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  {W : Type w} [AddCommGroup W] [Module R W]

/-- In a length-three resolution ending in a rank-one free module, alternating
lifts of the Koszul brackets produce the comparison pairing. This leaves the
choice of homogeneous lifts available in a graded application. -/
theorem resolutionPairing_of_alternatingKoszulLifts (q : V →ₗ[R] R)
    (d : W →ₗ[R] V) (z : R →ₗ[R] W) (qzero : ∀ y, q (d y) = 0)
    (ex : Function.Exact z d) (inj : Function.Injective z)
    (U : V →ₗ[R] V →ₗ[R] W) (alt : ∀ x, U x x = 0)
    (lift : ∀ x y, d (U x y) = q x • y - q y • x) :
    ∃ C : V →ₗ[R] W →ₗ[R] R,
      (∀ x y, z (C x y) = q x • y - U x (d y)) ∧
      (∀ x t, C x (z t) = q x * t) ∧ ∀ y, C (d y) y = 0 := by
  let T : V →ₗ[R] W →ₗ[R] W := (LinearMap.lsmul R W).comp q - U.compl₂ d
  have boundary (x : V) (y : W) : T x y ∈ LinearMap.range z := by
    apply (ex (T x y)).1
    change d (q x • y - U x (d y)) = 0
    rw [map_sub, map_smul, lift, qzero, zero_smul, sub_zero, sub_self]
  let C := LinearMap.codRestrict₂ T z inj boundary
  have eq (x : V) (y : W) : z (C x y) = q x • y - U x (d y) :=
    LinearMap.codRestrict₂_apply T z inj boundary x y
  refine ⟨C, eq, ?_, ?_⟩
  · intro x t
    have dz : d (z t) = 0 := (ex _).2 ⟨t,rfl⟩
    apply inj
    rw [eq, dz, map_zero, sub_zero]
    exact (z.map_smul (q x) t).symm
  · intro y
    apply inj
    rw [eq, qzero, zero_smul, alt, sub_zero, map_zero]

/-- Such alternating lifts can be constructed on any finite free first term
when two is invertible. No self-dual resolution is assumed. -/
theorem exists_alternatingKoszulLifts_of_exact {ι : Type*} [Fintype ι] (b : Basis ι R V)
    (q : V →ₗ[R] R) (d : W →ₗ[R] V) (ex : Function.Exact d q)
    (half : R) (halfSum : half + half = 1) :
    ∃ U : V →ₗ[R] V →ₗ[R] W, (∀ x, U x x = 0) ∧
      ∀ x y, d (U x y) = q x • y - q y • x := by
  classical
  let A : V →ₗ[R] V →ₗ[R] V := (LinearMap.lsmul R V).comp q
  let K := A - A.flip
  have pre (i j : ι) : ∃ w, d w = K (b i) (b j) := by
    apply (ex _).1
    change q (q (b i) • b j - q (b j) • b i) = 0
    simp only [map_sub, map_smul, smul_eq_mul, mul_comm (q (b i)) (q (b j)), sub_self]
  let M : Matrix ι ι W := fun i j => (pre i j).choose
  let F := Matrix.toLinearMap₂ b b M
  have push : F.compr₂ d = K := by
    apply LinearMap.ext_basis b b
    intro i j
    change d (Matrix.toLinearMap₂ b b M (b i) (b j)) = _
    rw [Matrix.toLinearMap₂_apply_basis]
    exact (pre i j).choose_spec
  have df (x y : V) : d (F x y) = q x • y - q y • x :=
    congrArg (fun t : V →ₗ[R] V →ₗ[R] V => t x y) push
  refine ⟨half • (F - F.flip), fun x => ?_, fun x y => ?_⟩
  · change half • (F x x - F x x) = 0
    rw [sub_self, smul_zero]
  · change d (half • (F x y - F y x)) = _
    rw [map_smul, map_sub, df, df]
    let a := q x • y - q y • x
    have neg : q y • x - q x • y = -a := (neg_sub _ _).symm
    change half • (a - (q y • x - q x • y)) = a
    rw [neg, sub_neg_eq_add, smul_add, ← add_smul, halfSum, one_smul]

/-- The middle comparison pairing furnished by exactness is alternating on
the middle differential and identifies the two outside maps. -/
theorem exists_resolutionPairing_of_exact {ι : Type*} [Fintype ι] (b : Basis ι R V)
    (q : V →ₗ[R] R) (d : W →ₗ[R] V) (z : R →ₗ[R] W)
    (ex₁ : Function.Exact d q) (ex₂ : Function.Exact z d) (inj : Function.Injective z)
    (half : R) (halfSum : half + half = 1) :
    ∃ C : V →ₗ[R] W →ₗ[R] R, (∀ x t, C x (z t) = q x * t) ∧ ∀ y, C (d y) y = 0 := by
  obtain ⟨U,alt,lift⟩ := exists_alternatingKoszulLifts_of_exact b q d ex₁ half halfSum
  obtain ⟨C,_,endpoints,alternating⟩ := resolutionPairing_of_alternatingKoszulLifts q d z
    (fun y => (ex₁ _).2 ⟨y,rfl⟩) ex₂ inj U alt lift
  exact ⟨C,endpoints,alternating⟩

end FanoThreefolds.PanelB
end

section
open Module MvPolynomial
universe u v w
namespace FanoThreefolds.PanelB

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projection_of_product_homogeneous {k : Type u} [Field k] {σ : Type v}
    (n : ℕ) (a b : MvPolynomial σ k) (hb : b ∈ homogeneousSubmodule σ k n) :
    homogeneousComponent n (a*b) = constantCoeff a • b := by
  let A := homogeneousSubmodule σ k
  have proj (i : ℕ) (f : MvPolynomial σ k) : GradedRing.proj A i f = homogeneousComponent i f := by
    rw [GradedRing.proj_apply, ← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply f i
  have prod : GradedRing.proj A n (a*b) = GradedRing.proj A 0 a * b := by
    rw [GradedRing.proj_apply, GradedRing.proj_apply]
    conv_lhs => rw [← Nat.zero_add n]
    exact DirectSum.coe_decompose_mul_add_of_right_mem A hb
  rw [← proj, prod, proj, homogeneousComponent_zero, MvPolynomial.C_mul']
  rfl

/-- A homogeneous short free resolution of type (1,5,5,1) can be put in
alternating middle form by a change of basis over the original field.
The conclusion applies to any finite equal middle rank. In particular it
does not assume that an alternating matrix or a homogeneous self-duality
has been chosen. -/
theorem constant_alternating_change_of_homogeneous_resolution
    {k : Type u} [Field k] [CharZero k] {σ : Type v} {ι : Type w} [Fintype ι] [DecidableEq ι]
    (q : (ι → MvPolynomial σ k) →ₗ[MvPolynomial σ k] MvPolynomial σ k)
    (d : (ι → MvPolynomial σ k) →ₗ[MvPolynomial σ k] (ι → MvPolynomial σ k))
    (z : MvPolynomial σ k →ₗ[MvPolynomial σ k] (ι → MvPolynomial σ k))
    (ex₁ : Function.Exact d q) (ex₂ : Function.Exact z d) (inj : Function.Injective z)
    (independent : LinearIndependent k fun i => q (Pi.basisFun (MvPolynomial σ k) ι i))
    (qdeg : ∀ i, q (Pi.basisFun (MvPolynomial σ k) ι i) ∈ homogeneousSubmodule σ k 2)
    (ddeg : ∀ i j, d (Pi.basisFun (MvPolynomial σ k) ι i) j ∈ homogeneousSubmodule σ k 1)
    (zdeg : ∀ i, z 1 i ∈ homogeneousSubmodule σ k 2) :
    ∃ T : Matrix ι ι k, IsUnit T ∧
      (∀ i, q (Pi.basisFun (MvPolynomial σ k) ι i) = ∑ j, T i j • z 1 j) ∧
      (let B : Matrix ι ι (MvPolynomial σ k) := fun i j =>
        ∑ a, T a i • d (Pi.basisFun (MvPolynomial σ k) ι j) a
       (∀ i, B i i = 0) ∧ ∀ i j, B i j + B j i = 0) := by
  classical
  let R := MvPolynomial σ k
  let b := Pi.basisFun R ι
  let half : R := MvPolynomial.C (2 : k)⁻¹
  have halfSum : half + half = 1 := by
    change MvPolynomial.C (2 : k)⁻¹ + MvPolynomial.C (2 : k)⁻¹ = 1
    rw [← map_add, show (2 : k)⁻¹ + (2 : k)⁻¹ = 1 by norm_num, map_one]
  obtain ⟨C, endpoints, alternating⟩ := exists_resolutionPairing_of_exact b q d z ex₁ ex₂ inj half halfSum
  let T : Matrix ι ι k := fun i j => constantCoeff (C (b i) (b j))
  have expand (f : (ι → R) →ₗ[R] R) (x : ι → R) :
      f x = ∑ i, f (b i) * x i := by
    have s : ∑ i, x i • b i = x := by simpa only [b,Pi.basisFun_repr] using b.sum_repr x
    calc f x = f (∑ i, x i • b i) := congrArg f s.symm
         _ = ∑ i, f (b i) * x i := by
           rw [map_sum]
           exact Finset.sum_congr rfl fun i _ => (f.map_smul (x i) (b i)).trans (mul_comm _ _)
  have eq (i : ι) : q (b i) = ∑ j, T i j • z 1 j := by
    have both : q (b i) = ∑ j, C (b i) (b j) * z 1 j :=
      (mul_one (q (b i))).symm.trans ((endpoints (b i) 1).symm.trans (expand (C (b i)) (z 1)))
    have top := congrArg (homogeneousComponent (σ := σ) (R := k) 2) both
    rw [homogeneousComponent_eq_self (qdeg i), map_sum] at top
    exact top.trans (Finset.sum_congr rfl fun j _ => projection_of_product_homogeneous 2 _ _ (zdeg j))
  have comp : (Fintype.linearCombination k (z 1)) ∘ T.row = fun i => q (b i) := by
    funext i
    exact (Fintype.linearCombination_apply k (z 1) (T.row i)).trans (eq i).symm
  have unit : IsUnit T := Matrix.linearIndependent_row_iff_isUnit.mp
    (LinearIndependent.of_comp (Fintype.linearCombination k (z 1)) (by rw [comp]; exact independent))
  let B : Matrix ι ι R := fun i j => ∑ a, T a i • d (b j) a
  have form (i j : ι) : homogeneousComponent (σ := σ) (R := k) 1 (C (d (b j)) (b i)) = B i j := by
    let f := C.flip (b i)
    change homogeneousComponent 1 (f (d (b j))) = _
    rw [expand f, map_sum]
    exact Finset.sum_congr rfl fun a _ => projection_of_product_homogeneous 1 _ _ (ddeg j a)
  have skew (x y : ι → R) : C (d x) y + C (d y) x = 0 := by
    simpa only [map_add, LinearMap.add_apply, alternating, zero_add, add_zero] using alternating (y+x)
  refine ⟨T, unit, eq, fun i => ?_, fun i j => ?_⟩
  · change B i i = 0
    rw [← form, alternating, map_zero]
  · change B i j + B j i = 0
    rw [← form, ← form, ← map_add, skew, map_zero]

end FanoThreefolds.PanelB
end

section
open MvPolynomial Matrix
universe u v
namespace FanoThreefolds.PanelB

namespace Plucker

/-- The vector of signed complementary Pfaffians, indexed by the omitted row. -/
def signedFive {R : Type*} [CommRing R] (p : Fin 10 → R) : Fin 5 → R :=
  ![five p 4, -five p 3, five p 2, -five p 1, five p 0]

theorem entries_mulVec_signedFive {R : Type*} [CommRing R] (p : Fin 10 → R) :
    (entries p).mulVec (signedFive p) = 0 := by
  funext i
  fin_cases i <;> simp [entries, signedFive, five, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- If all four-row Pfaffians vanish, the three-column relations produce
kernel vectors of the same degree as the original ten entries. -/
def tripleVectors {A : Type*} [AddCommGroup A] (p : Fin 10 → A) : Fin 6 → Fin 5 → A :=
  ![![p 4,-p 1,p 0,0,0], ![p 5,-p 2,0,p 0,0], ![p 6,-p 3,0,0,p 0],
    ![p 7,0,-p 2,p 1,0], ![p 8,0,-p 3,0,p 1], ![p 9,0,0,-p 3,p 2]]

set_option maxHeartbeats 2000000 in
theorem entries_mulVec_tripleVectors {R : Type*} [CommRing R]
    (p : Fin 10 → R) (h : ∀ i, five p i = 0) (a : Fin 6) :
    (entries p).mulVec (tripleVectors p a) = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp [five] at h0 h1 h2 h3
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [entries, tripleVectors, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination h0 | linear_combination -h0
          | linear_combination h1 | linear_combination -h1
          | linear_combination h2 | linear_combination -h2
          | linear_combination h3 | linear_combination -h3

theorem eq_zero_of_tripleVectors_eq_zero {A : Type*} [AddCommGroup A] (p : Fin 10 → A)
    (h : ∀ a, tripleVectors p a = 0) : p = 0 := by
  funext i
  fin_cases i
  · exact congrFun (h 0) 2
  · exact congrFun (h 3) 3
  · exact congrFun (h 5) 4
  · exact neg_eq_zero.mp (congrFun (h 2) 1)
  · exact congrFun (h 0) 0
  · exact congrFun (h 1) 0
  · exact congrFun (h 2) 0
  · exact congrFun (h 3) 0
  · exact congrFun (h 4) 0
  · exact congrFun (h 5) 0

theorem signedFive_span {R : Type*} [CommRing R] (p : Fin 10 → R) :
    Ideal.span (Set.range (signedFive p)) = Ideal.span (Set.range (five p)) := by
  have signed (i : Fin 5) : signedFive p i ∈ Ideal.span (Set.range (five p)) := by
    let J := Ideal.span (Set.range (five p))
    have h (j : Fin 5) : five p j ∈ J := Ideal.mem_span_range_self
    fin_cases i
    · exact h 4
    · exact J.neg_mem (h 3)
    · exact h 2
    · exact J.neg_mem (h 1)
    · exact h 0
  have ordinary (i : Fin 5) : five p i ∈ Ideal.span (Set.range (signedFive p)) := by
    let J := Ideal.span (Set.range (signedFive p))
    have hz (v : Fin 5) : signedFive p v ∈ J := Ideal.mem_span_range_self
    fin_cases i
    · exact hz 4
    · exact J.neg_mem_iff.mp (hz 3)
    · exact hz 2
    · exact J.neg_mem_iff.mp (hz 1)
    · exact hz 0
  exact le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr signed))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr ordinary))

end Plucker

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem tripleVectors_mem {R : Type*} [CommRing R] (P : AddSubgroup R)
    (p : Fin 10 → R) (hp : ∀ i, p i ∈ P) (a : Fin 6) (i : Fin 5) :
    Plucker.tripleVectors p a i ∈ P := by
  fin_cases a <;> fin_cases i <;>
    simp only [Plucker.tripleVectors, Matrix.cons_val_zero, Matrix.cons_val_succ] <;>
    first | exact hp _ | apply P.neg_mem; exact hp _ | exact P.zero_mem

private theorem entries_zero {R : Type*} [CommRing R] : Plucker.entries (0 : Fin 10 → R) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [Plucker.entries]

private theorem five_quadrics_homogeneous {k : Type u} [Field k] {σ : Type v}
    (p : Fin 10 → MvPolynomial σ k) (hp : ∀ i, IsHomogeneous (p i) 1) (i : Fin 5) :
    IsHomogeneous (Plucker.five p i) 2 := by
  have three (a b c d e g : Fin 10) : IsHomogeneous (p a*p b-p c*p d+p e*p g) 2 :=
    (((hp a).mul (hp b)).sub ((hp c).mul (hp d))).add ((hp e).mul (hp g))
  fin_cases i
  · exact three 0 7 1 5 2 4
  · exact three 0 8 1 6 3 4
  · exact three 0 9 2 6 3 5
  · exact three 1 9 2 8 3 7
  · exact three 4 9 5 8 6 7

private theorem component_one_of_quadric_multiple {k : Type u} [Field k] {σ : Type v}
    (f q : MvPolynomial σ k) (hq : q ∈ homogeneousSubmodule σ k 2) :
    homogeneousComponent 1 (f*q) = 0 := by
  let A := homogeneousSubmodule σ k
  have e : GradedRing.proj A 1 (f*q) = homogeneousComponent 1 (f*q) := by
    rw [GradedRing.proj_apply, ← DirectSum.Decomposition.decompose'_eq]
    exact MvPolynomial.decomposition.decompose'_apply (f*q) 1
  rw [← e, GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le A hq (by decide : ¬ 2 ≤ 1)

private def reversePfaffianSigns {A : Type*} [Neg A] (w : Fin 5 → A) : Fin 5 → A :=
  ![w 4, -w 3, w 2, -w 1, w 0]

private theorem reversePfaffianSigns_mem {A : Type*} [AddCommGroup A]
    (P : AddSubgroup A) (w : Fin 5 → A) (hw : ∀ i, w i ∈ P) (i : Fin 5) :
    reversePfaffianSigns w i ∈ P := by
  fin_cases i
  · exact hw 4
  · exact P.neg_mem (hw 3)
  · exact hw 2
  · exact P.neg_mem (hw 1)
  · exact hw 0

private theorem zero_of_reversePfaffianSigns {A : Type*} [AddCommGroup A]
    (w : Fin 5 → A) (hw : ∀ i, reversePfaffianSigns w i = 0) (i : Fin 5) : w i = 0 := by
  fin_cases i
  · exact hw 4
  · exact neg_eq_zero.mp (hw 3)
  · exact hw 2
  · exact neg_eq_zero.mp (hw 1)
  · exact hw 0

private theorem no_linear_multiple_of_quadratic_vector {k : Type u} [Field k] {σ : Type v}
    (w z : Fin 5 → MvPolynomial σ k) (hw : ∀ i, IsHomogeneous (w i) 1)
    (hz : ∀ i, IsHomogeneous (z i) 2) (mul : ∃ t, ∀ i, w i = t * z i) : w = 0 := by
  obtain ⟨t,eq⟩ := mul
  funext i
  exact (homogeneousComponent_eq_self (hw i)).symm.trans
    ((congrArg (homogeneousComponent 1) (eq i)).trans (component_one_of_quadric_multiple t (z i) (hz i)))

private theorem signed_pfaffian_nonzero_of_kernel {R : Type*} [CommRing R]
    (P : AddSubgroup R) (p : Fin 10 → R) (hp : ∀ i, p i ∈ P)
    (a : R) (ha : a ∈ P) (hn : a ≠ 0)
    (noLinear : ∀ w : Fin 5 → R, (∀ i, w i ∈ P) → (Plucker.entries p).mulVec w = 0 → w = 0) :
    ∃ i, Plucker.signedFive p i ≠ 0 := by
  classical
  by_contra! van
  have vanish : ∀ i, Plucker.five p i = 0 := zero_of_reversePfaffianSigns (Plucker.five p) van
  have pzero : p = 0 := Plucker.eq_zero_of_tripleVectors_eq_zero p fun j =>
    noLinear (Plucker.tripleVectors p j) (tripleVectors_mem P p hp j)
      (Plucker.entries_mulVec_tripleVectors p vanish j)
  have Mzero : Plucker.entries p = 0 := (congrArg Plucker.entries pzero).trans entries_zero
  let w : Fin 5 → R := fun _ => a
  have wzero : w = 0 := noLinear w (fun _ => ha) (by rw [Mzero, Matrix.zero_mulVec])
  exact hn (congrFun wzero 0)

private theorem signed_pfaffian_homogeneous {k : Type u} [Field k] {σ : Type v}
    (p : Fin 10 → MvPolynomial σ k) (hp : ∀ i, IsHomogeneous (p i) 1) (i : Fin 5) :
    IsHomogeneous (Plucker.signedFive p i) 2 :=
  reversePfaffianSigns_mem (homogeneousSubmodule σ k 2).toAddSubgroup (Plucker.five p)
    (five_quadrics_homogeneous p hp) i

private theorem constant_multiple_of_same_quadratic_degree {k : Type u} [Field k] {σ : Type v}
    (w t z : MvPolynomial σ k) (hw : IsHomogeneous w 2) (hz : IsHomogeneous z 2)
    (eq : w = t*z) : w = constantCoeff t • z :=
  (homogeneousComponent_eq_self hw).symm.trans ((congrArg (homogeneousComponent 2) eq).trans
    (projection_of_product_homogeneous 2 t z hz))

/-- A quadratic generator of the full polynomial kernel of a five-row
alternating linear matrix is a nonzero constant multiple of its signed
Pfaffian vector. The hypothesis on the kernel is supplied by exactness
at the second free module. -/
theorem pfaffians_of_quadratically_generated_kernel {k : Type u} [Field k]
    {σ : Type v} [Nonempty σ] (p : Fin 10 → MvPolynomial σ k)
    (hp : ∀ i, IsHomogeneous (p i) 1) (z : Fin 5 → MvPolynomial σ k)
    (hz : ∀ i, IsHomogeneous (z i) 2)
    (kernel : ∀ w, (Plucker.entries p).mulVec w = 0 → ∃ t, ∀ i, w i = t * z i) :
    ∃ c : k, c ≠ 0 ∧ ∀ i, Plucker.signedFive p i = c • z i := by
  classical
  let v : σ := Classical.choice ‹Nonempty σ›
  obtain ⟨j,hj⟩ := signed_pfaffian_nonzero_of_kernel (homogeneousSubmodule σ k 1).toAddSubgroup
    p hp (X v) (isHomogeneous_X k v) (X_ne_zero v)
    (fun w hw van => no_linear_multiple_of_quadratic_vector w z hw hz (kernel w van))
  obtain ⟨t,eq⟩ := kernel (Plucker.signedFive p) (Plucker.entries_mulVec_signedFive p)
  have scale (i : Fin 5) : Plucker.signedFive p i = constantCoeff t • z i :=
    constant_multiple_of_same_quadratic_degree _ t _ (signed_pfaffian_homogeneous p hp i) (hz i) (eq i)
  refine ⟨constantCoeff t, ?_, scale⟩
  intro h
  exact hj ((scale j).trans (by rw [h,zero_smul]))

end FanoThreefolds.PanelB
end

section
open Matrix Module MvPolynomial
universe u v
namespace FanoThreefolds.PanelB

private theorem idealSpan_mulVec_le {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (A : Matrix ι ι R) (w : ι → R) :
    Ideal.span (Set.range (A.mulVec w)) ≤ Ideal.span (Set.range w) := by
  apply Ideal.span_le.mpr
  apply Set.range_subset_iff.mpr
  intro i
  exact (Ideal.span (Set.range w)).sum_mem fun j _ =>
    (Ideal.span (Set.range w)).mul_mem_left (A i j) Ideal.mem_span_range_self

private theorem idealSpan_mulVec_eq_of_unit {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (hA : IsUnit A) (w : ι → R) :
    Ideal.span (Set.range (A.mulVec w)) = Ideal.span (Set.range w) := by
  obtain ⟨V,rfl⟩ := hA
  refine le_antisymm (idealSpan_mulVec_le _ _) ?_
  have inv := idealSpan_mulVec_le (↑(V⁻¹) : Matrix ι ι R) ((↑V : Matrix ι ι R).mulVec w)
  simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using inv

private theorem idealSpan_nonzero_scalar {k : Type*} [Field k] {σ : Type*} {ι : Type*}
    (c : k) (hc : c ≠ 0) (w : ι → MvPolynomial σ k) :
    Ideal.span (Set.range (fun i => c • w i)) = Ideal.span (Set.range w) := by
  have incl (t : k) (v : ι → MvPolynomial σ k) :
      Ideal.span (Set.range (fun i => t • v i)) ≤ Ideal.span (Set.range v) := by
    apply Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_)
    intro i
    rw [← MvPolynomial.C_mul']
    exact (Ideal.span _).mul_mem_left _ Ideal.mem_span_range_self
  refine le_antisymm (incl c w) ?_
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using incl c⁻¹ (fun i => c • w i)

/-- Every homogeneous exact polynomial resolution with the five quadratic
generators and degree shifts (0,2,3,5) has an actual alternating five-row
presentation of its defining ideal over the coefficient field. -/
theorem exists_pfaffian_generators_of_homogeneous_resolution
    {k : Type u} [Field k] [CharZero k] {σ : Type v} [Nonempty σ]
    (q : (Fin 5 → MvPolynomial σ k) →ₗ[MvPolynomial σ k] MvPolynomial σ k)
    (d : (Fin 5 → MvPolynomial σ k) →ₗ[MvPolynomial σ k] (Fin 5 → MvPolynomial σ k))
    (z : MvPolynomial σ k →ₗ[MvPolynomial σ k] (Fin 5 → MvPolynomial σ k))
    (ex₁ : Function.Exact d q) (ex₂ : Function.Exact z d) (inj : Function.Injective z)
    (independent : LinearIndependent k fun i => q (Pi.basisFun (MvPolynomial σ k) (Fin 5) i))
    (qdeg : ∀ i, q (Pi.basisFun (MvPolynomial σ k) (Fin 5) i) ∈ homogeneousSubmodule σ k 2)
    (ddeg : ∀ i j, d (Pi.basisFun (MvPolynomial σ k) (Fin 5) i) j ∈ homogeneousSubmodule σ k 1)
    (zdeg : ∀ i, z 1 i ∈ homogeneousSubmodule σ k 2) :
    ∃ p : Fin 10 → homogeneousSubmodule σ k 1,
      Ideal.span (Set.range (fun i => q (Pi.basisFun (MvPolynomial σ k) (Fin 5) i))) =
      Ideal.span (Set.range (Plucker.five (fun a => (p a : MvPolynomial σ k)))) := by
  classical
  let R := MvPolynomial σ k
  let b := Pi.basisFun R (Fin 5)
  obtain ⟨T,hT,ends,diag,skew⟩ := constant_alternating_change_of_homogeneous_resolution
    q d z ex₁ ex₂ inj independent qdeg ddeg zdeg
  let U : Matrix (Fin 5) (Fin 5) R := (MvPolynomial.C : k →+* R).mapMatrix T
  have hU : IsUnit U := hT.map ((MvPolynomial.C : k →+* R).mapMatrix)
  let B : Matrix (Fin 5) (Fin 5) R := U.transpose * d.toMatrix'
  have entries (i j : Fin 5) : B i j = ∑ a, T a i • d (b j) a := by
    change (∑ a, MvPolynomial.C (T a i) * d (Pi.single j 1) a) = _
    rw [show b j = Pi.single j 1 from Pi.basisFun_apply R (Fin 5) j]
    exact Finset.sum_congr rfl fun a _ => MvPolynomial.C_mul' (a := T a i) (p := d (Pi.single j 1) a)
  have homog (i j : Fin 5) : B i j ∈ homogeneousSubmodule σ k 1 := by
    rw [entries]
    exact (homogeneousSubmodule σ k 1).sum_mem fun a _ =>
      (homogeneousSubmodule σ k 1).smul_mem _ (ddeg j a)
  have alternating (i j : Fin 5) : B j i = -B i j := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [entries] using skew j i
  have diagonal (i : Fin 5) : B i i = 0 := (entries i i).trans (diag i)
  let p : Fin 10 → homogeneousSubmodule σ k 1 := fun a =>
    ⟨B (Plucker.pairs a).val.1 (Plucker.pairs a).val.2, homog _ _⟩
  let v : Fin 10 → R := fun a => (p a : R)
  have presentation : Plucker.entries v = B := by
    funext i j
    fin_cases i <;> fin_cases j
    · exact (diagonal 0).symm
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (alternating 0 1).symm
    · exact (diagonal 1).symm
    · rfl
    · rfl
    · rfl
    · exact (alternating 0 2).symm
    · exact (alternating 1 2).symm
    · exact (diagonal 2).symm
    · rfl
    · rfl
    · exact (alternating 0 3).symm
    · exact (alternating 1 3).symm
    · exact (alternating 2 3).symm
    · exact (diagonal 3).symm
    · rfl
    · exact (alternating 0 4).symm
    · exact (alternating 1 4).symm
    · exact (alternating 2 4).symm
    · exact (alternating 3 4).symm
    · exact (diagonal 4).symm
  have image (w : Fin 5 → R) (zero : (Plucker.entries v).mulVec w = 0) :
      ∃ t, ∀ i, w i = t * z 1 i := by
    have eq : U.transpose.mulVec (d w) = U.transpose.mulVec 0 := by
      simpa only [presentation, B, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
        Matrix.mulVec_zero] using zero
    have dw : d w = 0 := Matrix.mulVec_injective_of_isUnit (U.isUnit_transpose.mpr hU) eq
    obtain ⟨t,et⟩ := (ex₂ w).1 dw
    refine ⟨t,fun i => ?_⟩
    have one : z t = t • z 1 := by simpa only [smul_eq_mul, mul_one] using z.map_smul t 1
    exact congrFun (et.symm.trans one) i
  obtain ⟨c,hc,scale⟩ := pfaffians_of_quadratically_generated_kernel v (fun i => (p i).property)
    (z 1) zdeg image
  have qvec : (fun i => q (b i)) = U.mulVec (z 1) := by
    funext i
    change q (b i) = ∑ a, MvPolynomial.C (T i a) * z 1 a
    exact (ends i).trans (Finset.sum_congr rfl fun a _ =>
      (MvPolynomial.C_mul' (a := T i a) (p := z 1 a)).symm)
  refine ⟨p, ?_⟩
  change Ideal.span (Set.range (fun i => q (b i))) = Ideal.span (Set.range (Plucker.five v))
  rw [qvec, idealSpan_mulVec_eq_of_unit U hU, ← Plucker.signedFive_span,
    show Plucker.signedFive v = (fun i => c • z 1 i) from funext scale,
    idealSpan_nonzero_scalar c hc]

end FanoThreefolds.PanelB
end

section
open MvPolynomial Matrix
universe u
namespace FanoThreefolds.PanelB.ArtinianModel

def ternaryEntries {R : Type*} [CommRing R] (x y z : R) : Fin 10 → R :=
  ![-x,y,z,0,-z,0,-y,-x,x,0]

def quadraticGenerators {R : Type*} [CommRing R] (x y z : R) : Fin 5 → R :=
  ![x*y,x*z,y*z,x^2-y^2,x^2-z^2]

theorem signedFive_ternary {R : Type*} [CommRing R] (x y z : R) :
    Plucker.signedFive (ternaryEntries x y z) = quadraticGenerators x y z := by
  funext i
  fin_cases i <;> simp [Plucker.signedFive, Plucker.five, ternaryEntries, quadraticGenerators] <;> ring

private def syz {R : Type*} [CommRing R] (x y z : R) := Plucker.entries (ternaryEntries x y z)

private theorem syz_apply {R : Type*} [CommRing R] (x y z : R) (a : Fin 5 → R) :
    (syz x y z).mulVec a =
      ![-x*a 1 + y*a 2 + z*a 3, x*a 0 - z*a 2-y*a 4,
        -y*a 0+z*a 1-x*a 3+x*a 4, -z*a 0+x*a 2, y*a 1-x*a 2] := by
  funext i
  fin_cases i <;> simp [syz, Plucker.entries, ternaryEntries, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ] <;> ring

private def relation {R : Type*} [CommRing R] (x y z : R) (v : Fin 5 → R) :=
  x*y*v 0+x*z*v 1+y*z*v 2+(x^2-y^2)*v 3+(x^2-z^2)*v 4

private theorem relation_syz {R : Type*} [CommRing R] (x y z : R) (w : Fin 5 → R) :
    relation x y z ((syz x y z).mulVec w) = 0 := by
  rw [syz_apply]
  simp [relation]
  ring

variable {k : Type u} [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "x" => (X (0 : Fin 3) : R)
local notation "y" => (X (1 : Fin 3) : R)
local notation "z" => (X (2 : Fin 3) : R)

private theorem cancel_pair (i j l : Fin 3) (hi : l ≠ i) (hj : l ≠ j) (p : R)
    (mem : p * X l ∈ Ideal.span ({X i,X j} : Set R)) : p ∈ Ideal.span ({X i,X j} : Set R) := by
  have mem' : p * X l ∈ Ideal.span (X '' ({i,j} : Set (Fin 3))) := by simpa using mem
  simpa using Stacks.Cotangent.mem_span_X_image_of_mul_X_mem (by simp [hi,hj] : l ∉ ({i,j} : Set (Fin 3))) mem'

private theorem firstTwo (i j : Fin 3) :
    Ideal.Quotient.mk (Ideal.span ({X i,X j} : Set R)) (X i) = 0 ∧
    Ideal.Quotient.mk (Ideal.span ({X i,X j} : Set R)) (X j) = 0 :=
  ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)),
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))⟩

private theorem diag_coefficients (w : Fin 5 → R) (h : relation x y z w = 0) :
    ∃ a b c : R, w 3 = -z*a+x*c ∧ w 4 = y*b-x*c := by
  let Jxz := Ideal.span ({x,z} : Set R)
  let Jxy := Ideal.span ({x,y} : Set R)
  let Jyz := Ideal.span ({y,z} : Set R)
  have a3 : w 3 ∈ Jxz := by
    apply cancel_pair 0 2 1 (by decide) (by decide)
    apply cancel_pair 0 2 1 (by decide) (by decide)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (Ideal.Quotient.mk Jxz) h
    obtain ⟨xx,zz⟩ := firstTwo (k := k) 0 2
    simp only [relation, map_zero, map_mul, map_add, map_sub, map_pow, Jxz, xx, zz] at hh ⊢
    linear_combination -hh
  have a4 : w 4 ∈ Jxy := by
    apply cancel_pair 0 1 2 (by decide) (by decide)
    apply cancel_pair 0 1 2 (by decide) (by decide)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (Ideal.Quotient.mk Jxy) h
    obtain ⟨xx,yy⟩ := firstTwo (k := k) 0 1
    simp only [relation, map_zero, map_mul, map_add, map_sub, map_pow, Jxy, xx, yy] at hh ⊢
    linear_combination -hh
  have a34 : w 3+w 4 ∈ Jyz := by
    apply cancel_pair 1 2 0 (by decide) (by decide)
    apply cancel_pair 1 2 0 (by decide) (by decide)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrArg (Ideal.Quotient.mk Jyz) h
    obtain ⟨yy,zz⟩ := firstTwo (k := k) 1 2
    simp only [relation, map_zero, map_mul, map_add, map_sub, map_pow, Jyz, yy, zz] at hh ⊢
    linear_combination hh
  obtain ⟨U,V,h₃⟩ := Ideal.mem_span_pair.mp a3
  obtain ⟨W,T,h₄⟩ := Ideal.mem_span_pair.mp a4
  have uw : U+W ∈ Jyz := by
    apply cancel_pair 1 2 0 (by decide) (by decide)
    have m : w 3+w 4-(V*z+T*y) ∈ Jyz := Jyz.sub_mem a34 (Jyz.add_mem
      (Jyz.mul_mem_left _ (Ideal.subset_span (by simp))) (Jyz.mul_mem_left _ (Ideal.subset_span (by simp))))
    convert m using 1
    rw [← h₃, ← h₄]
    ring
  obtain ⟨A,B,huw⟩ := Ideal.mem_span_pair.mp uw
  refine ⟨-V-B*x, T+A*x, U-B*z, ?_, ?_⟩
  · rw [← h₃]
    ring
  · rw [← h₄]
    linear_combination x * huw.symm

private theorem edge_coefficients (a b c : R) (h : x*y*a+x*z*b+y*z*c=0) :
    ∃ A B : R, a=z*A ∧ b= -y*B ∧ c= -x*A+x*B := by
  have az : z ∣ x*y*a := ⟨-(x*b+y*c), by linear_combination h⟩
  have by' : y ∣ x*z*b := ⟨-(x*a+z*c), by linear_combination h⟩
  have noxy : ¬ z ∣ x*y := by rw [X_dvd_mul_iff]; simp [X_dvd_X]
  have noxz : ¬ y ∣ x*z := by rw [X_dvd_mul_iff]; simp [X_dvd_X]
  obtain ⟨A,eA⟩ := (X_dvd_mul_iff.mp az).resolve_left noxy
  obtain ⟨B,eB⟩ := (X_dvd_mul_iff.mp by').resolve_left noxz
  refine ⟨A,-B,eA,by simp [eB],?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (X_ne_zero (1 : Fin 3)) (X_ne_zero (2 : Fin 3)))
  rw [eA,eB] at h
  linear_combination h

/-- All polynomial syzygies of the five quadratic generators of the ternary
(1,3,1) Gorenstein algebra come from the explicit alternating linear matrix. -/
theorem kernel_quadraticGenerators (w : Fin 5 → R)
    (h : x*y*w 0+x*z*w 1+y*z*w 2+(x^2-y^2)*w 3+(x^2-z^2)*w 4=0) :
    ∃ v, (Plucker.entries (ternaryEntries x y z)).mulVec v = w := by
  obtain ⟨a,b,c,e3,e4⟩ := diag_coefficients w h
  let v : Fin 5 → R := ![a,b,c,0,0]
  let q := (syz x y z).mulVec v
  have hq : relation x y z q = 0 := relation_syz x y z v
  have q3 : q 3 = w 3 := by simp [q,v,syz_apply,e3]
  have q4 : q 4 = w 4 := by simp [q,v,syz_apply,e4]
  have remainder : x*y*(w 0-q 0)+x*z*(w 1-q 1)+y*z*(w 2-q 2)=0 := by
    change x*y*q 0+x*z*q 1+y*z*q 2+(x^2-y^2)*q 3+(x^2-z^2)*q 4=0 at hq
    rw [q3, q4] at hq
    linear_combination h - hq
  obtain ⟨A,B,h0,h1,h2⟩ := edge_coefficients _ _ _ remainder
  refine ⟨v+![0,0,0,A,B], ?_⟩
  change (syz x y z).mulVec (v+_) = w
  rw [Matrix.mulVec_add]
  change q+(syz x y z).mulVec ![0,0,0,A,B] = w
  rw [syz_apply]
  funext i
  fin_cases i
  · simp; linear_combination -h0
  · simp; linear_combination -h1
  · simp; linear_combination -h2
  · simpa using q3
  · simpa using q4

/-- The last syzygy is freely generated by the quadratic Pfaffian vector. -/
theorem kernel_ternaryEntries (w : Fin 5 → R) (h : (Plucker.entries (ternaryEntries x y z)).mulVec w = 0) :
    ∃ t : R, ∀ i, w i = t * quadraticGenerators x y z i := by
  change (syz x y z).mulVec w=0 at h
  rw [syz_apply] at h
  have r0 := congrFun h 0
  have r1 := congrFun h 1
  have r3 := congrFun h 3
  have r4 := congrFun h 4
  change -x*w 1+y*w 2+z*w 3=0 at r0
  change x*w 0-z*w 2-y*w 4=0 at r1
  change -z*w 0+x*w 2=0 at r3
  change y*w 1-x*w 2=0 at r4
  have xdiv : x ∣ z*w 0 := ⟨w 2,by linear_combination -r3⟩
  have ydiv : y ∣ z*w 0 := ⟨w 1,by linear_combination -r3-r4⟩
  obtain ⟨s,hs⟩ := (X_dvd_mul_iff.mp xdiv).resolve_left (by simp)
  rw [hs] at ydiv
  have rhs : y ∣ x*s := (X_dvd_mul_iff.mp ydiv).resolve_left (by simp)
  obtain ⟨t,ht⟩ := (X_dvd_mul_iff.mp rhs).resolve_left (by simp)
  have w0 : w 0=t*(x*y) := by rw [hs,ht]; ring
  have w2 : w 2=t*(y*z) := by
    apply mul_left_cancel₀ (X_ne_zero (0 : Fin 3))
    rw [w0] at r3
    linear_combination r3
  have w1 : w 1=t*(x*z) := by
    apply mul_left_cancel₀ (X_ne_zero (1 : Fin 3))
    rw [w2] at r4
    linear_combination r4
  refine ⟨t,fun i => ?_⟩
  fin_cases i
  · exact w0
  · exact w1
  · exact w2
  · apply mul_left_cancel₀ (X_ne_zero (2 : Fin 3))
    change z*w 3=z*(t*(x^2-y^2))
    rw [w1,w2] at r0
    linear_combination r0
  · apply mul_left_cancel₀ (X_ne_zero (1 : Fin 3))
    change y*w 4=y*(t*(x^2-z^2))
    rw [w0,w2] at r1
    linear_combination -r1

/-- The full polynomial complex of the Artinian normal form, including
injectivity in the last term and exactness at both free modules of rank five. -/
theorem exact_ternary_complex :
    let Q := quadraticGenerators x y z
    let d := (Plucker.entries (ternaryEntries x y z)).mulVecLin
    let t := LinearMap.toSpanSingleton R (Fin 5 → R) Q
    Function.Injective t ∧ Function.Exact t d ∧ Function.Exact d (Fintype.linearCombination R Q) ∧
      LinearIndependent k Q := by
  classical
  let Q := quadraticGenerators x y z
  let d := (Plucker.entries (ternaryEntries x y z)).mulVecLin
  let t := LinearMap.toSpanSingleton R (Fin 5 → R) Q
  have rel (w : Fin 5 → R) : Fintype.linearCombination R Q w = relation x y z w := by
    simp [Fintype.linearCombination_apply, relation, Q, quadraticGenerators, Fin.sum_univ_succ, smul_eq_mul]
    ring
  have ex : Function.Exact d (Fintype.linearCombination R Q) := by
    intro w
    rw [rel]
    constructor
    · intro h
      exact kernel_quadraticGenerators w h
    · rintro ⟨v,rfl⟩
      exact relation_syz x y z v
  refine ⟨fun a b eq => ?_, ?_, ex, ?_⟩
  · have e : a*(x*y)=b*(x*y) := congrFun eq 0
    exact mul_right_cancel₀ (mul_ne_zero (X_ne_zero _) (X_ne_zero _)) e
  · intro w
    constructor
    · intro hw
      obtain ⟨a,e⟩ := kernel_ternaryEntries w hw
      exact ⟨a,funext fun i => (e i).symm⟩
    · rintro ⟨a,rfl⟩
      change d (a • Q)=0
      rw [map_smul]
      have hq : d Q=0 := by
        change (Plucker.entries (ternaryEntries x y z)).mulVec (quadraticGenerators x y z)=0
        rw [← signedFive_ternary, Plucker.entries_mulVec_signedFive]
      rw [hq,smul_zero]
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    let w : Fin 5 → R := fun j => C (c j)
    have zero : Fintype.linearCombination R Q w = 0 := by
      simpa only [Fintype.linearCombination_apply, w, smul_eq_mul, MvPolynomial.C_mul'] using hc
    obtain ⟨v,ev⟩ := (ex w).1 zero
    have e := congrArg (fun a : Fin 5 → R => constantCoeff (a i)) ev
    change constantCoeff ((syz x y z).mulVec v i)=constantCoeff (C (c i) : R) at e
    rw [syz_apply, constantCoeff_C] at e
    fin_cases i <;> simpa using e.symm

end FanoThreefolds.PanelB.ArtinianModel
end
