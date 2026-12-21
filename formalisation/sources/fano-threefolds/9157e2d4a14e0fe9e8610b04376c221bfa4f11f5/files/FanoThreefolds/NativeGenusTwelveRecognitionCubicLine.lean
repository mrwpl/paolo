import FanoThreefolds.NativeGenusBoundImageLine
import FanoThreefolds.PanelBLinearSectionOpen
import FanoThreefolds.NativeGenusNineExistenceCoefficientImage

/-! A line on an arbitrary cubic in four variables over the original field.

Specialize the dominant family of cubics with a marked line. The compact
parameter used for specialization is a projective skew matrix. Requiring
the cubic to vanish on the span of every two columns suffices, since two
columns of any nonzero skew matrix are independent. -/

open AlgebraicGeometry CategoryTheory MvPolynomial
open DelPezzo.LowDegreeIncidence.Cubic
open FanoThreefolds.PanelB (projectiveAvoidanceOpen mem_projectiveAvoidanceOpen_iff)

universe u
namespace FanoThreefolds.PanelE.GenusTwelveRecognition.CubicLine
noncomputable section

variable {k : Type u} [Field k]
private abbrev R (k : Type u) [Field k] := MvPolynomial (Fin 20) k
private abbrev Pair := Fin 4 × Fin 4
private abbrev Index (k : Type u) := Pair ⊕ (Pair × k × k)

private def ix (i j : Fin 4) : Fin 16 := finProdFinEquiv (i,j)

private def col (P : Fin 16 → k) (i j : Fin 4) (s t : k) : Fin 4 → k :=
  fun l => s * P (ix l i) + t * P (ix l j)

private def universalCol (i j : Fin 4) (s t : k) (l : Fin 4) :
    MvPolynomial (Fin 16) (R k) :=
  C (C s) * X (ix l i) + C (C t) * X (ix l j)

private def eqn (k : Type u) [Field k] : Index k → MvPolynomial (Fin 16) (R k)
  | .inl (i,j) => X (ix i j) + X (ix j i)
  | .inr ((i,j),s,t) => eval₂Hom C (universalCol i j s t)
      (homogeneousForm (X : Fin 20 → R k)).val

private theorem eqn_hom (i : Index k) : ∃ d, (eqn k i).IsHomogeneous d := by
  rcases i with ⟨i,j⟩ | ⟨⟨i,j⟩,s,t⟩
  · exact ⟨1,(isHomogeneous_X (R k) (ix i j)).add (isHomogeneous_X _ _)⟩
  · have h : (homogeneousForm (X : Fin 20 → R k)).val.IsHomogeneous 3 :=
      (homogeneousForm _).property
    have hu (l : Fin 4) : (universalCol i j s t l).IsHomogeneous 1 :=
      (isHomogeneous_C_mul_X (C s) (ix l i)).add (isHomogeneous_C_mul_X (C t) (ix l j))
    exact ⟨1 * 3,h.eval₂ C _ (isHomogeneous_C (Fin 16)) hu⟩

private theorem evaluate (x : Fin 20 → k) (P : Fin 16 → k) (i j : Fin 4) (s t : k) :
    eval P (MvPolynomial.map (eval x) (eqn k (.inr ((i,j),s,t)))) =
      eval (col P i j s t) (homogeneousForm x).val := by
  let ψ := eval₂Hom (eval x) P
  have hc : ψ.comp C = eval x := RingHom.ext fun r => eval₂Hom_C _ _ r
  have hu : (fun l => ψ (universalCol i j s t l)) = col P i j s t := by
    funext l
    simp only [ψ,universalCol,col,map_add,map_mul,eval₂Hom_C,eval₂Hom_X',eval_C]
  rw [MvPolynomial.eval_map]
  change ψ (eval₂Hom C (universalCol i j s t) (homogeneousForm (X : Fin 20 → R k)).val) = _
  rw [map_eval₂Hom,hc,hu]
  change eval₂ (eval x) (col P i j s t) (homogeneousForm (X : Fin 20 → R k)).val = _
  rw [eval₂_eq_eval_map,map_homogeneousForm]
  have e : (eval x) ∘ X = x := funext fun l => eval_X (f := x) l
  rw [e]

private theorem avoid_iff [IsAlgClosed k] (x : Fin 20 → k) :
    (⟨RingHom.ker (eval x),RingHom.ker_isPrime _⟩ : PrimeSpectrum (R k)) ∈
      projectiveAvoidanceOpen (n := 15) (eqn k) ↔
      ∀ P : Fin 16 → k, (∀ i j, P (ix i j) + P (ix j i) = 0) →
      (∀ i j s t, eval (col P i j s t) (homogeneousForm x).val = 0) → P = 0 := by
  rw [mem_projectiveAvoidanceOpen_iff (n := 15) (eqn k) eqn_hom (eval x) C (eval_C (f := x))]
  constructor
  · intro h P skew zero
    apply h P
    rintro (⟨i,j⟩ | ⟨⟨i,j⟩,s,t⟩)
    · simpa only [eqn,map_add,MvPolynomial.map_X,eval_X] using skew i j
    · exact (evaluate x P i j s t).trans (zero i j s t)
  · intro h P zero
    apply h P
    · intro i j
      simpa only [eqn,map_add,MvPolynomial.map_X,eval_X] using zero (.inl (i,j))
    · intro i j s t
      exact (evaluate x P i j s t).symm.trans (zero (.inr ((i,j),s,t)))

private def marked (x : Fin 20 → k) (p : Fin 16) : k :=
  let u : Fin 4 → k := ![1,0,x 16,x 18]
  let v : Fin 4 → k := ![0,1,x 17,x 19]
  let ij : Pair := (finProdFinEquiv (m := 4) (n := 4)).symm p
  u ij.1 * v ij.2 - v ij.1 * u ij.2

private theorem marked_at (x : Fin 20 → k) (i j : Fin 4) :
    marked x (ix i j) =
      ![1,0,x 16,x 18] i * ![0,1,x 17,x 19] j -
      ![0,1,x 17,x 19] i * ![1,0,x 16,x 18] j := by
  simp only [marked,ix,Equiv.symm_apply_apply]

private theorem marked_col (x : Fin 20 → k) (i j : Fin 4) (s t : k) :
    eval (col (marked x) i j s t) (homogeneousForm (coefficients x)).val = 0 := by
  let w := col (marked x) i j s t
  have z : w 2 = lineZ x (w 0) (w 1) := by
    simp [w,col,marked_at,lineZ]
    ring
  have v : w 3 = lineW x (w 0) (w 1) := by
    simp [w,col,marked_at,lineW]
    ring
  have val : eval w (homogeneousForm (coefficients x)).val =
      form (coefficients x) (w 0) (w 1) (w 2) (w 3) := by
    simp only [homogeneousForm,form,normalTerms,map_add,map_mul,map_pow,eval_X,eval_C]
  exact val.trans (by rw [z,v]; exact restrict_to_line x _ _)

private theorem marked_outside [IsAlgClosed k] (x : Fin 20 → k) :
    (⟨RingHom.ker (eval (coefficients x)),RingHom.ker_isPrime _⟩ : PrimeSpectrum (R k)) ∉
      projectiveAvoidanceOpen (n := 15) (eqn k) := by
  intro h
  have bad := (avoid_iff _).mp h (marked x) (fun i j => by
    rw [marked_at,marked_at]
    ring) (marked_col x)
  have := congrFun bad (ix 0 1)
  simp [marked_at] at this

set_option maxHeartbeats 1000000 in
private theorem evaluate_coefficients (x : Fin 20 → k) :
    (eval x).comp (coordinateMap k).toRingHom = eval (coefficients x) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [coordinateMap]
  · intro j
    fin_cases j <;> simp [coordinateMap,coefficients]

private theorem cubic_outside [IsAlgClosed k] [CharZero k] (a : Fin 20 → k) :
    (⟨RingHom.ker (eval a),RingHom.ker_isPrime _⟩ : PrimeSpectrum (R k)) ∉
      projectiveAvoidanceOpen (n := 15) (eqn k) := by
  let U := projectiveAvoidanceOpen (n := 15) (eqn k)
  let g := Spec.map (CommRingCat.ofHom (coordinateMap k).toRingHom)
  letI : IsDominant g := isDominant_coefficientMorphism k
  intro hit
  obtain ⟨y,hy⟩ := g.denseRange.exists_mem_open U.isOpen ⟨_,hit⟩
  obtain ⟨_,⟨h,rfl⟩,hy',sub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show y ∈ g ⁻¹' (U : Set _) from hy) (U.isOpen.preimage g.continuous)
  have ne : h ≠ 0 := by
    rintro rfl
    exact (PrimeSpectrum.mem_basicOpen 0 y).mp hy' (Ideal.zero_mem _)
  have someValue : ∃ x : Fin 20 → k, eval x h ≠ 0 := by
    by_contra! allZero
    exact ne (MvPolynomial.funext fun x => by simpa only [map_zero] using allZero x)
  obtain ⟨x,nz⟩ := someValue
  let q : PrimeSpectrum (R k) := ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩
  have openMem : q ∈ PrimeSpectrum.basicOpen h :=
    (PrimeSpectrum.mem_basicOpen h q).mpr (fun mem => nz (RingHom.mem_ker.mp mem))
  have eq : g q = (⟨RingHom.ker (eval (coefficients x)),RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (R k)) := by
    apply PrimeSpectrum.ext
    ext r
    change ((eval x).comp (coordinateMap k).toRingHom) r = 0 ↔ eval (coefficients x) r = 0
    rw [evaluate_coefficients]
  have inside : g q ∈ U := sub openMem
  rw [eq] at inside
  exact marked_outside x inside

/-- A normalized pair of independent columns spanning a line on any
quaternary cubic, including the singular and reducible fibres. -/
theorem exists_line [IsAlgClosed k] [CharZero k] (F : MvPolynomial (Fin 4) k)
    (h : F.IsHomogeneous 3) :
    ∃ (i j : Fin 4) (p q : Fin 4 → k), i ≠ j ∧ p i = 1 ∧ p j = 0 ∧ q i = 0 ∧ q j = 1 ∧
      ∀ s t : k, eval (fun l => s * p l + t * q l) F = 0 := by
  obtain ⟨a,ha⟩ := homogeneousForm_surjective (⟨F,h⟩ : homogeneousSubmodule (Fin 4) k 3)
  have val : (homogeneousForm a).val = F := congrArg Subtype.val ha
  have bad := mt (avoid_iff a).mpr (cubic_outside a)
  push Not at bad
  obtain ⟨P,skew,zero,nz⟩ := bad
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nz
  obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := 4)).surjective t
  change P (ix i j) ≠ 0 at nt
  have diag (l : Fin 4) : P (ix l l) = 0 :=
    (mul_eq_zero.mp ((two_mul _).trans (skew l l))).resolve_left (by norm_num)
  have nt' : P (ix j i) ≠ 0 := fun h => nt (by simpa only [h,add_zero] using skew i j)
  refine ⟨i,j,fun l => (P (ix i j))⁻¹ * P (ix l j),fun l => (P (ix j i))⁻¹ * P (ix l i),
    (by intro e; subst j; exact nt (diag i)), inv_mul_cancel₀ nt,
    by simp only [diag,mul_zero], by simp only [diag,mul_zero], inv_mul_cancel₀ nt',?_⟩
  intro s t
  have eq : (fun l => s * ((P (ix i j))⁻¹ * P (ix l j)) +
      t * ((P (ix j i))⁻¹ * P (ix l i))) =
      col P j i (s * (P (ix i j))⁻¹) (t * (P (ix j i))⁻¹) := by
    funext l
    simp only [col,mul_assoc]
  rw [← val]
  exact (congrArg (fun v => eval v (homogeneousForm a).val) eq).trans (zero _ _ _ _)

end
end FanoThreefolds.PanelE.GenusTwelveRecognition.CubicLine
