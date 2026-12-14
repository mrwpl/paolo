import StacksFrontier.RingTheory.Smooth.Field
import StacksFrontier.RingTheory.Smooth.RegularLocalRing.ClosedPointRegularity
import StacksFrontier.RingTheory.Smooth.CotangentAtMaximalIdeal
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension
import StacksFrontier.RingTheory.LocalRing.MaximalIdealSqQuotient

open IsLocalRing

universe u v
namespace FanoThreefolds.PanelE.QuadricNet

/-- Every integral affine threefold of finite type over the original field
has a rational closed point with a four-dimensional first jet algebra. -/
theorem exists_rational_point_four_jets (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Type v) [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (dim : ringKrullDim A = 3) :
    ∃ (m : Ideal A) (hm : m.IsMaximal), letI := hm;
      Nonempty ((A ⧸ m) ≃ₐ[k] k) ∧
        Module.finrank k (Localization.AtPrime m ⧸ maximalIdeal (Localization.AtPrime m)^2) = 4 := by
  classical
  letI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  letI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  letI : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : Algebra.IsSmoothAt k (⊥ : Ideal A) :=
    (Algebra.isSmoothAt_bot_iff_isSeparableExtension k A k (FractionRing A)).mpr
      (Algebra.isSeparableExtension_of_perfectField k (FractionRing A))
  obtain ⟨f, hf, smooth⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal A)
  have jac : (⊥ : Ideal A).jacobson = ⊥ :=
    (inferInstance : IsJacobsonRing A).out (Ideal.isRadical_bot : (⊥ : Ideal A).IsRadical)
  obtain ⟨m, ⟨_, hm⟩, hfm⟩ := (Ideal.eq_jacobson_iff_notMem.mp jac) f hf
  letI : m.IsMaximal := hm
  let R := Localization.AtPrime m
  have smoothOpen : ∃ g ∉ m, Algebra.Smooth k (Localization.Away g) := ⟨f, hfm, smooth⟩
  have regularity : (∃ g ∉ m, Algebra.Smooth k (Localization.Away g)) ↔ IsRegularLocalRing R :=
    (Algebra.isSmoothAt_tfae_of_isAlgClosed (k := k) m R).out 4 1
  letI : IsRegularLocalRing R := regularity.mp smoothOpen
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    ⟨(algebraMap k (A ⧸ m)).injective, residue_algebraMap_surjective k A m⟩
  have dimR : ringKrullDim R = 3 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m R,
      ← (Algebra.FiniteType.ringKrullDim_eq_height_of_isMaximal_and_length_eq_ringKrullDim k A).1 m]
    exact dim
  let ek : k ≃ₐ[k] ResidueField R := e.trans
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal m R).restrictScalars k)
  have res : Module.finrank k (ResidueField R) = 1 := by
    rw [← ek.toLinearEquiv.finrank_eq, Module.finrank_self]
  letI : Module.Finite k (ResidueField R) := Module.Finite.equiv ek.toLinearEquiv
  have cot : Module.finrank k (CotangentSpace R) = 3 := by
    have mul := Module.finrank_mul_finrank k (ResidueField R) (CotangentSpace R)
    rw [res,one_mul] at mul
    rw [← mul]
    have regular := ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).trans dimR
    exact_mod_cast regular
  refine ⟨m, hm, ⟨e.symm⟩, ?_⟩
  change Module.finrank k (R ⧸ maximalIdeal R ^ 2) = 4
  rw [Stacks.LocalRing.MaximalIdealSq.finrank_quotient_maximalIdeal_sq k R, cot, res]

end FanoThreefolds.PanelE.QuadricNet
