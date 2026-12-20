import FanoThreefolds.LowGenusAffineFirstJets
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

open MvPolynomial IsLocalRing

universe u v
namespace FanoThreefolds.PanelE.QuadricNet

/-- Transport the genuine stalk-jet dimension across a polynomial presentation
of an affine chart, with the marked rational point at the polynomial origin. -/
theorem chart_linear_part_rank {k : Type u} [Field k] {A : Type v} [CommRing A] [Algebra k A]
    (φ : MvPolynomial (Fin 6) k →ₐ[k] A) (surj : Function.Surjective φ)
    (m : Ideal A) [m.IsMaximal] (center : (idealOfVars (Fin 6) k).map φ = m)
    (atZero : ∀ a ∈ RingHom.ker φ, a.coeff 0 = 0)
    (R : Type*) [CommRing R] [Algebra A R] [IsLocalization.AtPrime R m] [IsLocalRing R]
    [Algebra k R] [IsScalarTower k A R] (jets : Module.finrank k (R ⧸ maximalIdeal R ^ 2) = 4) :
    Module.finrank k (((RingHom.ker φ).restrictScalars k).map (homogeneousComponent 1)) = 3 := by
  let ψ := (Ideal.Quotient.mkₐ k (m ^ 2)).comp φ
  have onto : Function.Surjective ψ := (Ideal.Quotient.mkₐ_surjective k _).comp surj
  have ker : RingHom.ker ψ = RingHom.ker φ ⊔ idealOfVars (Fin 6) k ^ 2 := by
    calc RingHom.ker ψ = (m ^ 2).comap φ := by
           ext a
           exact Ideal.Quotient.eq_zero_iff_mem
      _ = RingHom.ker φ ⊔ idealOfVars (Fin 6) k ^ 2 := by
           rw [← center, ← Ideal.map_pow, Ideal.comap_map_of_surjective' φ surj, sup_comm]
  let first := (Ideal.quotientEquivAlgOfEq k ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := ψ) onto)
  let second := (IsLocalization.AtPrime.equivQuotMaximalIdealPow m R 2).restrictScalars k
  exact rank_linear_parts_of_four_jets _ atZero
    ((first.trans second).toLinearEquiv.finrank_eq.trans jets)

/-- A presentation of a three-dimensional integral affine chart by its six
centred coordinates has height three, independently of singularities elsewhere. -/
theorem chart_kernel_height {k : Type u} [Field k] {A : Type v} [CommRing A] [IsDomain A]
    [Algebra k A] (φ : MvPolynomial (Fin 6) k →ₐ[k] A) (surj : Function.Surjective φ)
    (dim : ringKrullDim A = 3) : (RingHom.ker φ).height = 3 := by
  let S := MvPolynomial (Fin 6) k
  let p : Ideal S := RingHom.ker φ
  letI : p.IsPrime := RingHom.ker_isPrime φ
  let e := Ideal.quotientKerAlgEquivOfSurjective (f := φ) surj
  have dimQ : ringKrullDim (S ⧸ p) = 3 := (ringKrullDim_eq_of_ringEquiv e.toRingEquiv).trans dim
  have dimS : ringKrullDim S = 6 := by
    calc
      ringKrullDim S = (Nat.card (Fin 6) : WithBot ℕ∞) :=
        Stacks.MvPolynomial.ringKrullDim_mvPolynomial k (Fin 6)
      _ = 6 := by
        rw [Nat.card_fin]
        first | exact WithBot.coe_ofNat (α := ℕ∞) 6 | norm_num
  have eq := Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k S p
  rw [dimS,dimQ] at eq
  obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top_of_isPrime (I := p))
  change p.height = 3
  rw [← hn] at eq ⊢
  have eqENat : (6 : ℕ∞) = (n : ℕ∞) + 3 := WithBot.coe_injective eq
  have num : (6 : ℕ) = n+3 := ENat.coe_inj.mp eqENat
  obtain rfl : n = 3 := by omega
  rfl

end FanoThreefolds.PanelE.QuadricNet
