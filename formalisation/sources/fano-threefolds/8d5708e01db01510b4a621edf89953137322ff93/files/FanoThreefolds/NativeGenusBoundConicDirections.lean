import FanoThreefolds.NativeGenusBoundRationalJacobian
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension

/-! Coefficient directions at the two marks of a conic. At a generic
mark the chosen transverse coordinate can be any transcendental element.
At a mark of transcendence degree at most one all two-row minors vanish. -/

open Polynomial
universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericConic
open GenericLine

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  {K : Type v} [Field K] [Algebra k K]

private theorem dimension [IsDomain A] {s : Set A} (b : IsTranscendenceBasis k ((↑) : s → A)) :
    ringKrullDim A = (Cardinal.toENat (Cardinal.mk s) : WithBot ℕ∞) := by
  have h := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u,u,u,0}
    k A (FractionRing A)).1
  letI : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have frac : IsTranscendenceBasis k (algebraMap A (FractionRing A) ∘ ((↑) : s → A)) :=
    b.algebraMap_comp
  rw [← frac.cardinalMk_eq_trdeg] at h
  exact h

theorem transverse [CharZero k] [IsDomain A] (dim : ringKrullDim A = 3)
    (ψ : A →ₐ[k] K) (inj : Function.Injective ψ) (t : A) (tr : Transcendental k t) :
    ∃ x y : A, ∃ D E : Derivation k K K,
      D (ψ t) = 0 ∧ E (ψ t) = 0 ∧
      D (ψ x) = 1 ∧ E (ψ x) = 0 ∧ D (ψ y) = 0 ∧ E (ψ y) = 1 := by
  classical
  have one : AlgebraicIndepOn k id ({t} : Set A) :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set A))).mpr tr
  obtain ⟨s,inc,basis⟩ := exists_isTranscendenceBasis_superset one
  let i : s := ⟨t,inc (Set.mem_singleton _)⟩
  have card : Cardinal.toENat (Cardinal.mk s) = 3 :=
    WithBot.coe_injective ((dimension basis).symm.trans dim)
  have size : Nat.card s = 3 := by
    change ENat.toNat (Cardinal.toENat (Cardinal.mk s)) = 3
    simpa using congrArg ENat.toNat card
  letI : Finite s := Nat.finite_of_card_ne_zero (by omega)
  let e : MvPolynomial s k →ₐ[k] A := MvPolynomial.aeval ((↑) : s → A)
  let v : s → K[X] := fun _ => Polynomial.X
  let φ : MvPolynomial s k →ₐ[k] K[X] := MvPolynomial.aeval v
  have d : ringKrullDim (MvPolynomial s k) = 3 := by
    rw [Stacks.MvPolynomial.ringKrullDim_mvPolynomial k s,size]
    norm_num
  have inject : Function.Injective e := basis.1
  have live : Function.Injective (ψ.comp e) := inj.comp inject
  obtain ⟨x,y,D,E,dt,et,dx,ex,dy,ey⟩ := horizontal_directions d φ (MvPolynomial.X i)
    (MvPolynomial.aeval_X v i) (ψ.comp e) live
  have et₀ : ψ t = ψ.comp e (MvPolynomial.X i) :=
    congrArg ψ (MvPolynomial.aeval_X ((↑) : s → A) i).symm
  exact ⟨e x,e y,D,E,(congrArg D et₀).trans dt,(congrArg E et₀).trans et,dx,ex,dy,ey⟩

/-- This argument over a domain avoids any integrality requirement on
the transcendence basis subalgebra. -/
theorem algebraic_constant {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Algebra R K] (inj : Function.Injective (algebraMap R K))
    (d : Derivation R K K) {x : K} (alg : IsAlgebraic R x) : d x = 0 := by
  by_contra ne
  have descend : ∀ n : ℕ, ∀ p : R[X], p.natDegree ≤ n → aeval x p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p le hit
      by_cases deg : p.natDegree = 0
      · have eq := eq_C_of_natDegree_eq_zero deg
        have val := (congrArg (aeval x : R[X] →ₐ[R] K) eq.symm).trans hit
        rw [aeval_C] at val
        exact eq.trans ((congrArg C (inj (val.trans (map_zero _).symm))).trans (map_zero _))
      · have z := d.map_aeval p x
        rw [hit,map_zero,smul_eq_mul] at z
        have less := (natDegree_derivative_lt deg).trans_le le
        have zero := ih p.derivative.natDegree less p.derivative le_rfl
          ((mul_eq_zero.mp z.symm).resolve_right ne)
        exact (deg (Polynomial.derivative_eq_zero.mp zero)).elim
  obtain ⟨p,nz,hit⟩ := alg
  exact nz (descend p.natDegree p le_rfl hit)

variable [CharZero k]

private theorem killed_on_basis [IsDomain A] (ψ : A →ₐ[k] K) (inj : Function.Injective ψ)
    {s : Set A} (b : IsTranscendenceBasis k ((↑) : s → A))
    (δ : Derivation k K K) (kill : ∀ i : s, δ (ψ i) = 0) (y : A) : δ (ψ y) = 0 := by
  let R := Algebra.adjoin k (Set.range ((↑) : s → A))
  let f : R →ₐ[k] K := ψ.comp R.val
  have h : ∀ r : R, δ (f r) = 0 := by
    rintro ⟨a,ha⟩
    change δ (ψ a) = 0
    induction ha using Algebra.adjoin_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact kill i
    | algebraMap c => rw [ψ.commutes,δ.map_algebraMap]
    | add _ _ _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂,zero_add]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul,δ.leibniz,h₁,h₂,smul_zero,smul_zero,zero_add]
  letI : CharZero R := charZero_of_injective_algebraMap (algebraMap k R).injective
  letI : Algebra R K := f.toAlgebra
  let g : A →ₐ[R] K := { ψ.toRingHom with commutes' := fun _ => rfl }
  let d : Derivation R K K := {
    toFun := δ
    map_add' := map_add δ
    map_smul' := by
      intro r x
      change δ (f r * x) = f r * δ x
      rw [δ.leibniz,h,smul_zero,add_zero,smul_eq_mul]
    map_one_eq_zero' := δ.map_one_eq_zero
    leibniz' := δ.leibniz }
  letI : Algebra.IsAlgebraic R A := b.isAlgebraic
  have alg : IsAlgebraic R y := Algebra.IsAlgebraic.isAlgebraic y
  have faithful : Function.Injective (algebraMap R K) := fun _ _ h => Subtype.ext (inj h)
  exact algebraic_constant faithful d (alg.algHom g)

theorem dependent_of_small [IsDomain A] (ψ : A →ₐ[k] K) (inj : Function.Injective ψ)
    (dim : ringKrullDim A ≤ 1) : Dependent ψ := by
  intro D E x y
  by_cases alg : IsAlgebraic k x
  · rw [algebraic_constant (algebraMap k K).injective D (alg.algHom ψ),
      algebraic_constant (algebraMap k K).injective E (alg.algHom ψ),zero_mul,mul_zero]
  have one : AlgebraicIndepOn k id ({x} : Set A) :=
    (algebraicIndependent_singleton_iff (⟨x,rfl⟩ : ({x} : Set A))).mpr alg
  obtain ⟨s,inc,b⟩ := exists_isTranscendenceBasis_superset one
  have small : s.Subsingleton := by
    apply Cardinal.mk_le_one_iff_set_subsingleton.mp
    apply Cardinal.toENat_le_one.mp
    apply WithBot.coe_le_coe.mp
    rw [← dimension b,WithBot.coe_one]
    exact dim
  let δ := D (ψ x) • E - E (ψ x) • D
  have kill : ∀ i : s, δ (ψ i) = 0 := by
    intro i
    rw [small i.property (inc (Set.mem_singleton _))]
    change D (ψ x) * E (ψ x) - E (ψ x) * D (ψ x) = 0
    ring
  have h := killed_on_basis ψ inj b δ kill y
  change D (ψ x) * E (ψ y) - E (ψ x) * D (ψ y) = 0 at h
  exact (sub_eq_zero.mp h).trans (mul_comm _ _)

theorem dependent_of_kernel (ψ : A →ₐ[k] K) (dim : ringKrullDim (A ⧸ RingHom.ker ψ) ≤ 1) :
    Dependent ψ := by
  let I := RingHom.ker ψ
  letI : I.IsPrime := RingHom.ker_isPrime ψ
  letI : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have h := dependent_of_small (Ideal.kerLiftAlg ψ) (Ideal.kerLiftAlg_injective ψ) dim
  exact fun D E x y => h D E (Ideal.Quotient.mk I x) (Ideal.Quotient.mk I y)

end FanoThreefolds.PanelE.GenusBound.GenericConic
