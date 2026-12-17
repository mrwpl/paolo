import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! A dimension test for simultaneous equations on the closure of a
polynomially parametrized set. All points obtained are over the ground field. -/

open MvPolynomial

universe u
namespace FanoThreefolds.PanelE.GenusBound.Products

variable {k : Type u} [Field k] {σ τ : Type}

noncomputable def keep (k : Type u) [Field k] (s : Set τ) :
    MvPolynomial τ k →ₐ[k] MvPolynomial τ k := by
  classical
  exact aeval fun i => if i ∈ s then X i else 0

theorem keep_X (s : Set τ) (i : τ) [Decidable (i ∈ s)] :
    keep k s (X i) = if i ∈ s then X i else 0 := by
  classical
  by_cases h : i ∈ s <;> simp [keep,h]

theorem keep_comp {s t : Set τ} (h : s ⊆ t) (f : MvPolynomial τ k) :
    keep k s (keep k t f) = keep k s f := by
  classical
  have e : (keep k s).comp (keep k t) = keep k s := by
    ext i
    by_cases hi : i ∈ t
    · simp [keep_X,hi]
    · simp [keep_X,hi,show i ∉ s from mt (@h i) hi]
  exact DFunLike.congr_fun e f

variable (F : σ → MvPolynomial τ k)

noncomputable abbrev relations : Ideal (MvPolynomial σ k) := RingHom.ker (aeval F)

noncomputable def parameterPrime (s : Set τ) : Ideal (MvPolynomial σ k ⧸ relations F) :=
  RingHom.ker ((keep k s).toRingHom.comp
    (Ideal.Quotient.lift (relations F) (aeval F).toRingHom fun _ h => h))

theorem parameter_prime (s : Set τ) : (parameterPrime F s).IsPrime :=
  RingHom.ker_isPrime _

theorem mk_mem_parameter (s : Set τ) (P : MvPolynomial σ k) :
    Ideal.Quotient.mk (relations F) P ∈ parameterPrime F s ↔ keep k s (aeval F P) = 0 :=
  Iff.rfl

theorem parameter_antitone {s t : Set τ} (h : s ⊆ t) :
    parameterPrime F t ≤ parameterPrime F s := by
  intro a ha
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [mk_mem_parameter] at ha ⊢
  rw [← keep_comp h,ha,map_zero]

theorem parameter_step {s t : Set τ} (h : s ⊆ t) (i : σ)
    (off : keep k s (F i) = 0) (on : keep k t (F i) ≠ 0) :
    (parameterPrime F t).height + 1 ≤ (parameterPrime F s).height := by
  letI := parameter_prime F t
  letI := parameter_prime F s
  apply Ideal.height_add_one_le_of_lt_of_isPrime
  refine lt_of_le_not_ge (parameter_antitone F h) fun rev => ?_
  have mem : Ideal.Quotient.mk (relations F) (X i) ∈ parameterPrime F s := by
    rw [mk_mem_parameter,aeval_X]
    exact off
  have bad := rev mem
  rw [mk_mem_parameter,aeval_X] at bad
  exact on bad

private theorem vertex_iff (origin : ∀ i, keep k (∅ : Set τ) (F i) = 0) (P : MvPolynomial σ k) :
    Ideal.Quotient.mk (relations F) P ∈ parameterPrime F ∅ ↔ aeval (0 : σ → k) P = 0 := by
  have e : (keep k (∅ : Set τ)).comp (aeval F) =
      (Algebra.ofId k (MvPolynomial τ k)).comp (aeval (0 : σ → k)) := by
    ext i
    simp [origin]
  rw [mk_mem_parameter]
  have ep : keep k (∅ : Set τ) (aeval F P) = C (aeval (0 : σ → k) P) := DFunLike.congr_fun e P
  rw [ep]
  exact C_eq_zero

/-- Fewer equations than the height of the vertex have a nonzero common point.
Only equations vanishing at the vertex are considered. -/
theorem nonzero_solution [IsAlgClosed k] [Finite σ] (origin : ∀ i, keep k (∅ : Set τ) (F i) = 0)
    {m : ℕ} (large : (m : ℕ∞) < (parameterPrime F ∅).height)
    (E : Fin m → MvPolynomial σ k) (zero : ∀ i, aeval (0 : σ → k) (E i) = 0) :
    ∃ a : σ → k, a ≠ 0 ∧ a ∈ zeroLocus k (relations F) ∧ ∀ i, aeval a (E i) = 0 := by
  classical
  let A := MvPolynomial σ k ⧸ relations F
  let π := Ideal.Quotient.mk (relations F)
  let P := parameterPrime F ∅
  let t : Finset A := Finset.univ.image (fun i => π (E i))
  let I : Ideal A := Ideal.span (t : Set A)
  have small : t.card ≤ m := Finset.card_image_le.trans (by simp)
  by_contra none
  have mini : P ∈ I.minimalPrimes := by
    refine ⟨⟨parameter_prime F ∅,Ideal.span_le.mpr ?_⟩,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ t from hx)
      exact (vertex_iff F origin _).mpr (zero i)
    · intro J hJ _
      letI : J.IsPrime := hJ.1
      let Q := Ideal.comap π J
      letI : Q.IsPrime := Ideal.comap_isPrime π J
      intro x hx
      obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp := (vertex_iff F origin p).mp hx
      change p ∈ Q
      rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := k) Q]
      intro a ha
      have rel : a ∈ zeroLocus k (relations F) := by
        intro f hf
        apply ha f
        change π f ∈ J
        rw [show π f = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf]
        exact J.zero_mem
      have eq : ∀ i, aeval a (E i) = 0 := fun i => ha (E i) (hJ.2 (Ideal.subset_span
        (show π (E i) ∈ t from Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)))
      have z : a = 0 := Classical.byContradiction fun hn => none ⟨a,hn,rel,eq⟩
      subst a
      exact hp
  have bound : P.height ≤ (t.card : ℕ∞) :=
    Ideal.height_le_card_of_mem_minimalPrimes_span_finset mini
  exact (not_lt_of_ge (bound.trans (by exact_mod_cast small))) large

end FanoThreefolds.PanelE.GenusBound.Products
