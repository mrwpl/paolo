import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Etale.Field
import StacksFrontier.RingTheory.CompleteIntersection.RingMap.Criteria
import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

open scoped IntermediateField.algebraAdjoinAdjoin Polynomial

universe u v
namespace FanoThreefolds.PanelE.GenusBound.GenericLine

variable {k : Type u} [Field k] {K : Type v} [Field K] [Algebra k K]

/-- Coordinate derivatives on a transcendence basis extend through its
rational function field and then through the separable algebraic extension.
The two extensions use the formally étale derivation lemma. -/
private theorem derivation_on_basis [CharZero k] {ι : Type*}
    {x : ι → K} (basis : IsTranscendenceBasis k x) (v : ι → K) :
    ∃ D : Derivation k K K, ∀ i, D (x i) = v i := by
  let R := Algebra.adjoin k (Set.range x)
  let L := IntermediateField.adjoin k (Set.range x)
  let e : MvPolynomial ι k ≃ₐ[k] R := basis.1.aevalEquiv
  letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval x).toAlgebra
  let δ : Derivation k (MvPolynomial ι k) K := MvPolynomial.mkDerivation k v
  have lift (b : R) : MvPolynomial.aeval x (e.symm b) = (b : K) := by
    rw [← basis.1.algebraMap_aevalEquiv]
    exact congrArg (fun z : R => (z : K)) (e.apply_symm_apply b)
  let d : Derivation k R K :=
    { δ.toLinearMap.comp e.symm.toLinearMap with
      map_one_eq_zero' := by simp
      leibniz' := by
        intro a b
        change δ (e.symm (a * b)) = a • δ (e.symm b) + b • δ (e.symm a)
        rw [map_mul,δ.leibniz]
        change MvPolynomial.aeval x (e.symm a) * δ (e.symm b) +
          MvPolynomial.aeval x (e.symm b) * δ (e.symm a) = _
        rw [lift,lift]
        rfl }
  letI : Algebra.FormallyEtale R L := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors R)
  obtain ⟨dL,atR⟩ := RingHom.exists_derivation_of_formallyEtale (B := L) d
  letI : Algebra.IsAlgebraic L K := basis.isAlgebraic_field
  letI : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  obtain ⟨D,atL⟩ := RingHom.exists_derivation_of_formallyEtale (B := K) dL
  refine ⟨D,fun i => ?_⟩
  have xi : (e (MvPolynomial.X i) : K) = x i :=
    (basis.1.algebraMap_aevalEquiv (MvPolynomial.X i)).trans (MvPolynomial.aeval_X x i)
  rw [← xi]
  change D (algebraMap R K (e (MvPolynomial.X i))) = _
  rw [IsScalarTower.algebraMap_apply R L K,atL,atR]
  change δ (e.symm (e (MvPolynomial.X i))) = _
  rw [e.symm_apply_apply]
  exact MvPolynomial.mkDerivation_X k v i

variable {A : Type u} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]

private theorem basis_size {s : Set A} (basis : IsTranscendenceBasis k ((↑) : s → A))
    (dim : ringKrullDim A = 3) : Nat.card s = 3 := by
  have hdim := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{u,u,u,0}
    k A (FractionRing A)).1
  letI : Algebra.IsAlgebraic A (FractionRing A) := IsLocalization.isAlgebraic _ (nonZeroDivisors A)
  have frac : IsTranscendenceBasis k (algebraMap A (FractionRing A) ∘ ((↑) : s → A)) :=
    basis.algebraMap_comp
  rw [← frac.cardinalMk_eq_trdeg] at hdim
  have card : Cardinal.toENat (Cardinal.mk s) = 3 := WithBot.coe_injective (hdim.symm.trans dim)
  change ENat.toNat (Cardinal.toENat (Cardinal.mk s)) = 3
  simpa using congrArg ENat.toNat card

private theorem three_coordinates (t : A) (tr : Transcendental k t)
    (dim : ringKrullDim A = 3) :
    ∃ s : Set A, IsTranscendenceBasis k ((↑) : s → A) ∧ t ∈ s ∧
      ∃ x ∈ s, ∃ y ∈ s, x ≠ t ∧ y ≠ t ∧ y ≠ x := by
  classical
  have one : AlgebraicIndepOn k id ({t} : Set A) :=
    (algebraicIndependent_singleton_iff (⟨t,rfl⟩ : ({t} : Set A))).mpr tr
  obtain ⟨s,inc,basis⟩ := exists_isTranscendenceBasis_superset one
  have nt : t ∈ s := inc (Set.mem_singleton _)
  let i : s := ⟨t,nt⟩
  have hcard := basis_size basis dim
  letI : Finite s := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype s := Fintype.ofFinite s
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨j,_,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i}) (t := Finset.univ) (by simp [hcard])
  have ji : j ≠ i := by simpa using out
  obtain ⟨l,_,notPair⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {j,i}) (t := Finset.univ) (by simp [ji,hcard])
  have neq : l ≠ j ∧ l ≠ i := by simpa using notPair
  exact ⟨s,basis,nt,j,j.property,l,l.property,fun e => ji (Subtype.ext e),
    fun e => neq.2 (Subtype.ext e),fun e => neq.1 (Subtype.ext e)⟩

/-- At a generic point of an affine threefold, choose two independent
horizontal directions killing the chosen line parameter. The parameter
is transcendental because it maps to the indeterminate along the line. -/
theorem horizontal_directions [CharZero k] (dim : ringKrullDim A = 3)
    (φ : A →ₐ[k] K[X]) (t : A) (coordinate : φ t = Polynomial.X)
    (η : A →ₐ[k] K) (inj : Function.Injective η) :
    ∃ x y : A, ∃ D E : Derivation k K K,
      D (η t) = 0 ∧ E (η t) = 0 ∧
      D (η x) = 1 ∧ E (η x) = 0 ∧ D (η y) = 0 ∧ E (η y) = 1 := by
  classical
  have tr : Transcendental k t := by
    intro h
    have h' := h.algHom φ
    rw [coordinate] at h'
    exact (Polynomial.transcendental_X (R := K)).restrictScalars
      (algebraMap k K).injective h'
  obtain ⟨s,basis,ht,x,hx,y,hy,xt,yt,yx⟩ := three_coordinates t tr dim
  have ind : AlgebraicIndependent k (fun a : s => η a) := basis.1.map' inj
  have image : AlgebraicIndepOn k id (η '' s) := AlgebraicIndependent.image (s := s) (f := η) ind
  obtain ⟨B,le,hB⟩ := exists_isTranscendenceBasis_superset image
  obtain ⟨D,d⟩ := derivation_on_basis hB (fun z => if z.val = η x then 1 else 0)
  obtain ⟨E,e⟩ := derivation_on_basis hB (fun z => if z.val = η y then 1 else 0)
  have hd (a : A) (ha : a ∈ s) : D (η a) = if a = x then 1 else 0 := by
    simpa only [inj.eq_iff] using d ⟨η a,le ⟨a,ha,rfl⟩⟩
  have he (a : A) (ha : a ∈ s) : E (η a) = if a = y then 1 else 0 := by
    simpa only [inj.eq_iff] using e ⟨η a,le ⟨a,ha,rfl⟩⟩
  exact ⟨x,y,D,E,(hd t ht).trans (if_neg xt.symm),(he t ht).trans (if_neg yt.symm),
    (hd x hx).trans (if_pos rfl),(he x hx).trans (if_neg yx.symm),
    (hd y hy).trans (if_neg yx),(he y hy).trans (if_pos rfl)⟩

end FanoThreefolds.PanelE.GenusBound.GenericLine
