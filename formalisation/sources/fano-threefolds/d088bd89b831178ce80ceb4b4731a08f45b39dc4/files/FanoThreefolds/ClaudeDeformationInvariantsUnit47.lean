import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import StacksFrontier.RingTheory.DedekindDomain.TFAE
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
import StacksCore.RingTheory.Spectrum.Prime.Topology

/-!
# Unit 47: commutative algebra for the curve comparison

* `exists_dedekind₄₇`: for a finitely generated domain `A₀` of dimension `≤ 1` over a field
  `k` of characteristic zero and a finite extension `L` of its fraction field, the integral closure
  of `A₀` in `L` is a Dedekind domain, of finite type over `A₀`, with fraction field `L`.
* `exists_away_lift₄₇`: an algebra map of finite type into the fraction field of a domain `R`
  factors through a localisation `R[1/d]`, `d ≠ 0` (spreading out).
* `exists_curve_cover₄₇`: given a prime `q` of a finite type `A`-algebra `A'` over a prime `p`
  of `A` with `dim A/p ≤ 1`, there is a Dedekind domain `R` finite type over `A` (a normalisation
  of the curve `V(p)` in a finite extension of its function field), with a maximal ideal over any
  given maximal `m ⊇ p`, and a map `A' → R[1/d]` over `A`.
* completion facts: the completion `Â` of a Noetherian ring at a maximal ideal is a complete
  Noetherian local ring with a prime over every prime contained in `m`, and every subalgebra of
  `Â` has connected spectrum.
-/

set_option linter.style.haveILetI false

universe u

namespace FanoThreefolds.PanelF.Claude20261208

open scoped nonZeroDivisors TensorProduct

theorem exists_dedekind₄₇ (k : Type u) [Field k] [CharZero k] (A₀ : Type u) [CommRing A₀]
    [IsDomain A₀] [Algebra k A₀] [Algebra.FiniteType k A₀] (hdim : ringKrullDim A₀ ≤ 1)
    (L : Type u) [Field L] [Algebra (FractionRing A₀) L]
    [Algebra A₀ L] [IsScalarTower A₀ (FractionRing A₀) L] [FiniteDimensional (FractionRing A₀) L] :
    IsDedekindDomain (integralClosure A₀ L) ∧ Algebra.FiniteType A₀ (integralClosure A₀ L) ∧
      IsFractionRing (integralClosure A₀ L) L := by
  classical
  let K := FractionRing A₀
  obtain ⟨s, g, hginj, hgfin⟩ := exists_finite_inj_algHom_of_fg k A₀
  let P := MvPolynomial (Fin s) k
  letI : Algebra P A₀ := g.toRingHom.toAlgebra
  haveI hPA : Module.Finite P A₀ := hgfin
  letI : Algebra P L := ((algebraMap A₀ L).comp g.toRingHom).toAlgebra
  haveI : IsScalarTower P A₀ L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hPinj : Function.Injective (algebraMap P A₀) := hginj
  -- dimension of the polynomial ring
  haveI : Algebra.IsIntegral P A₀ := Algebra.IsIntegral.of_finite P A₀
  haveI : FaithfulSMul P A₀ := (faithfulSMul_iff_algebraMap_injective P A₀).2 hPinj
  have hdimP : ringKrullDim P ≤ 1 := by
    rw [Algebra.IsIntegral.ringKrullDim_eq P A₀]; exact hdim
  haveI : IsDedekindDomain P :=
    Stacks.isDedekindDomain_iff_isIntegrallyClosed_ringKrullDim_le_one.2
      ⟨inferInstance, inferInstance, hdimP⟩
  -- the fraction field of `P` and the finite extension `L`
  let KP := FractionRing P
  letI : Algebra KP K := FractionRing.liftAlgebra P K
  haveI : IsScalarTower P KP K := FractionRing.isScalarTower_liftAlgebra P K
  haveI : FiniteDimensional KP K := inferInstance
  letI : Algebra KP L := ((algebraMap K L).comp (algebraMap KP K)).toAlgebra
  haveI : IsScalarTower KP K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower P K L := IsScalarTower.of_algebraMap_eq (fun p => by
    rw [IsScalarTower.algebraMap_apply P A₀ L, IsScalarTower.algebraMap_apply P A₀ K,
      ← IsScalarTower.algebraMap_apply A₀ K L])
  haveI : IsScalarTower P KP L := IsScalarTower.of_algebraMap_eq (fun p => by
    rw [IsScalarTower.algebraMap_apply KP K L, ← IsScalarTower.algebraMap_apply P KP K,
      ← IsScalarTower.algebraMap_apply P K L])
  haveI : FiniteDimensional KP L := Module.Finite.trans K L
  haveI : CharZero KP := charZero_of_injective_algebraMap (algebraMap k KP).injective
  -- the integral closure
  let C := integralClosure A₀ L
  letI : Algebra P C := ((algebraMap A₀ C).comp (algebraMap P A₀)).toAlgebra
  haveI : IsScalarTower P A₀ C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower P C L := IsScalarTower.of_algebraMap_eq (fun p => rfl)
  haveI : IsIntegralClosure C P L := by
    refine ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ?_, ?_⟩⟩
    · have hx' : IsIntegral A₀ x := hx.tower_top
      exact ⟨⟨x, hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact isIntegral_trans (R := P) (A := A₀) _ y.2
  have hded : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain P KP L C
  have hfinC : Module.Finite P C := IsIntegralClosure.finite P KP L C
  have hfrac : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension P KP L C
  refine ⟨hded, ?_, hfrac⟩
  haveI : Module.Finite A₀ C := Module.Finite.of_restrictScalars_finite P A₀ C
  exact inferInstance

/-- **Spreading out.** A map of finite type `A' → Frac R` over `A` factors through `R[1/d]`. -/
theorem exists_away_lift₄₇ {R L A A' : Type u} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    [IsFractionRing R L] [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.FiniteType A A']
    (φ : A →+* R) (θ : A' →+* L) (hθ : θ.comp (algebraMap A A') = (algebraMap R L).comp φ) :
    ∃ d : R, d ≠ 0 ∧ ∃ g : A' →+* Localization.Away d,
      g.comp (algebraMap A A') = (algebraMap R (Localization.Away d)).comp φ := by
  classical
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := A')
  obtain ⟨b, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (s.image θ)
  let d : R := (b : R)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hdL : algebraMap R L d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  let ι : Localization.Away d →+* L := IsLocalization.Away.lift d (isUnit_iff_ne_zero.2 hdL)
  have hιeq : ∀ r : R, ι (algebraMap R _ r) = algebraMap R L r :=
    fun r => IsLocalization.Away.lift_eq d _ r
  have hinjR : Function.Injective (algebraMap R (Localization.Away d)) :=
    IsLocalization.injective (Localization.Away d)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hd0)
  have hι : Function.Injective ι := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
    intro x y
    rw [hιeq, hιeq]
    exact ⟨fun h => by rw [hinjR h], fun h => by rw [IsFractionRing.injective R L h]⟩
  letI : Algebra A L := (θ.comp (algebraMap A A')).toAlgebra
  letI : Algebra A (Localization.Away d) := ((algebraMap R _).comp φ).toAlgebra
  let θₐ : A' →ₐ[A] L := { θ with commutes' := fun a => rfl }
  have hcomm : ∀ a : A, ι (algebraMap A (Localization.Away d) a) = algebraMap A L a := by
    intro a
    change ι (algebraMap R _ (φ a)) = θ (algebraMap A A' a)
    rw [hιeq]
    exact (congrArg (fun f => f a) hθ).symm
  let ιₐ : Localization.Away d →ₐ[A] L := { ι with commutes' := hcomm }
  have hle : θₐ.range ≤ ιₐ.range := by
    rw [← Algebra.map_top, ← hs, ← Algebra.adjoin_image]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨r, hr⟩ := hb (θ a) (Finset.mem_image_of_mem θ ha)
    refine (AlgHom.mem_range ιₐ).2
      ⟨IsLocalization.mk' (Localization.Away d) r ⟨d, Submonoid.mem_powers d⟩, ?_⟩
    have h1 := IsLocalization.mk'_spec (Localization.Away d) r ⟨d, Submonoid.mem_powers d⟩
    have h2 := congrArg ι h1
    rw [map_mul, hιeq, hιeq] at h2
    rw [hr, Algebra.smul_def] at h2
    change ι _ = θ a
    exact mul_right_cancel₀ hdL (h2.trans (mul_comm _ _))
  let g : A' →ₐ[A] Localization.Away d :=
    (AlgEquiv.ofInjective ιₐ hι).symm.toAlgHom.comp
      (θₐ.codRestrict ιₐ.range (fun x => hle ⟨x, rfl⟩))
  refine ⟨d, hd0, g.toRingHom, ?_⟩
  ext a
  exact g.commutes a

/-- **The finite cover of the curve.** -/
theorem exists_curve_cover₄₇ (k : Type u) [Field k] [CharZero k] (A : Type u) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime]
    (hdim : ringKrullDim (A ⧸ p) ≤ 1) (A' : Type u) [CommRing A'] [Algebra A A']
    [Algebra.FiniteType A A'] (q : Ideal A') [q.IsPrime] (hq : q.comap (algebraMap A A') = p)
    (m : Ideal A) [m.IsMaximal] (hm : p ≤ m) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDedekindDomain R) (φ : A →+* R), φ.FiniteType ∧
      (∃ M : Ideal R, M.IsMaximal ∧ M.comap φ = m) ∧
      ∃ d : R, d ≠ 0 ∧ ∃ g : A' →+* Localization.Away d,
        g.comp (algebraMap A A') = (algebraMap R (Localization.Away d)).comp φ := by
  classical
  let A₀ := A ⧸ p
  let S := A' ⧸ q
  have hpq : p ≤ q.comap (algebraMap A A') := hq.ge
  let f₀ : A₀ →+* S := Ideal.quotientMap q (algebraMap A A') hpq
  have hf₀ : Function.Injective f₀ := Ideal.quotientMap_injective' hq.le
  letI : Algebra A₀ S := f₀.toAlgebra
  haveI : IsScalarTower A A₀ S := IsScalarTower.of_algebraMap_eq (fun a => rfl)
  haveI : Algebra.FiniteType A S :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ A q) Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType A₀ S := Algebra.FiniteType.of_restrictScalars_finiteType A A₀ S
  haveI : Algebra.FiniteType k A₀ :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
  let F := FractionRing S
  have hA₀F : Function.Injective (algebraMap A₀ F) := by
    rw [IsScalarTower.algebraMap_eq A₀ S F]
    exact (IsFractionRing.injective S F).comp hf₀
  let κ : FractionRing A₀ →ₐ[A₀] F :=
    IsFractionRing.liftAlgHom (A := A₀) (g := Algebra.ofId A₀ F) hA₀F
  let P := FractionRing A₀ ⊗[A₀] S
  let ev : P →ₐ[A₀] F := Algebra.TensorProduct.productMap κ (IsScalarTower.toAlgHom A₀ S F)
  haveI : Nontrivial P := ev.toRingHom.domain_nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal P
  let L := P ⧸ M
  letI : Field L := Ideal.Quotient.field M
  haveI : Algebra.FiniteType (FractionRing A₀) L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (FractionRing A₀) M)
      Ideal.Quotient.mk_surjective
  haveI : FiniteDimensional (FractionRing A₀) L :=
    finite_of_finite_type_of_isJacobsonRing (FractionRing A₀) L
  obtain ⟨hded, hft, hfrac⟩ := exists_dedekind₄₇ k A₀ hdim L
  let R := integralClosure A₀ L
  let φ : A →+* R := (algebraMap A₀ R).comp (Ideal.Quotient.mk p)
  have hA₀L : Function.Injective (algebraMap A₀ L) := by
    rw [IsScalarTower.algebraMap_eq A₀ (FractionRing A₀) L]
    exact (algebraMap (FractionRing A₀) L).injective.comp (IsFractionRing.injective A₀ _)
  have hA₀R : Function.Injective (algebraMap A₀ R) := fun a b h => hA₀L (congrArg Subtype.val h)
  refine ⟨R, inferInstance, hded, φ, ?_, ?_, ?_⟩
  · exact RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.2 hft)
      (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)
  · haveI : (m.map (Ideal.Quotient.mk p)).IsMaximal :=
      Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hm)
    obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R)
      (m.map (Ideal.Quotient.mk p))
      (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hA₀R]; exact bot_le)
    refine ⟨Q, hQ, ?_⟩
    have e1 : Q.comap φ = (Q.comap (algebraMap A₀ R)).comap (Ideal.Quotient.mk p) := rfl
    rw [e1]
    change (Q.under A₀).comap (Ideal.Quotient.mk p) = m
    rw [hQc, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hm]
  · haveI : IsDomain R := hded.toIsDomain
    let θ : A' →+* L := (Ideal.Quotient.mk M).comp
      ((Algebra.TensorProduct.includeRight : S →ₐ[A₀] P).toRingHom.comp (Ideal.Quotient.mk q))
    refine exists_away_lift₄₇ φ θ ?_
    ext a
    change Ideal.Quotient.mk M (Algebra.TensorProduct.includeRight (f₀ (Ideal.Quotient.mk p a))) =
      ((algebraMap A₀ R (Ideal.Quotient.mk p a) : R) : L)
    have h1 : (Algebra.TensorProduct.includeRight : S →ₐ[A₀] P) (f₀ (Ideal.Quotient.mk p a)) =
        algebraMap A₀ P (Ideal.Quotient.mk p a) :=
      (Algebra.TensorProduct.includeRight : S →ₐ[A₀] P).commutes _
    rw [h1]
    rfl

/-! ### Completion facts -/

section Completion

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (m : Ideal A)

theorem completion_isMaximal₄₇ [m.IsMaximal] :
    (m.map (algebraMap A (AdicCompletion m A))).IsMaximal :=
  AdicCompletion.isMaximal_map_of_le m m le_rfl m.fg_of_isNoetherianRing

theorem completion_isAdicComplete₄₇ :
    IsAdicComplete (m.map (algebraMap A (AdicCompletion m A))) (AdicCompletion m A) :=
  AdicCompletion.isAdicComplete_self m m.fg_of_isNoetherianRing

theorem completion_isLocalRing₄₇ [m.IsMaximal] : IsLocalRing (AdicCompletion m A) := by
  haveI := completion_isMaximal₄₇ m
  haveI := completion_isAdicComplete₄₇ m
  exact isLocalRing_of_isAdicComplete_maximal (m.map (algebraMap A (AdicCompletion m A)))

theorem completion_comap_maximal₄₇ [m.IsMaximal] :
    (m.map (algebraMap A (AdicCompletion m A))).comap (algebraMap A (AdicCompletion m A)) = m := by
  haveI := completion_isMaximal₄₇ m
  exact (Ideal.IsMaximal.eq_of_le ‹m.IsMaximal›
    (Ideal.comap_ne_top _ (Ideal.IsMaximal.ne_top inferInstance)) Ideal.le_comap_map).symm

/-- A prime of the completion over any prime `p ⊆ m` (going down for the flat completion). -/
theorem completion_exists_prime₄₇ [m.IsMaximal] (p : Ideal A) [p.IsPrime] (hpm : p ≤ m) :
    ∃ Q : Ideal (AdicCompletion m A), Q.IsPrime ∧
      Q.comap (algebraMap A (AdicCompletion m A)) = p := by
  haveI := completion_isMaximal₄₇ m
  haveI : (m.map (algebraMap A (AdicCompletion m A))).LiesOver m :=
    ⟨(completion_comap_maximal₄₇ m).symm⟩
  obtain ⟨P, -, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := m)
    (m.map (algebraMap A (AdicCompletion m A))) hpm
  exact ⟨P, hP, hPo.over.symm⟩

end Completion

/-- Every subring of a local ring has connected spectrum. -/
theorem connectedSpace_subalgebra₄₇ {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] (S : Subalgebra A B) : ConnectedSpace (PrimeSpectrum S) := by
  haveI : Nontrivial S := inferInstance
  rw [PrimeSpectrum.connectedSpace_iff_isIdempotentElem]
  intro e he
  have he' : IsIdempotentElem (e : B) := congrArg Subtype.val he
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (e : B) with hu | hu
  · right
    apply Subtype.ext
    have h := he'.eq
    have : (e : B) * e = e * 1 := by rw [h, mul_one]
    exact hu.mul_left_cancel this
  · left
    apply Subtype.ext
    have h := he'.eq
    have : (1 - (e : B)) * e = (1 - (e : B)) * 0 := by
      rw [sub_mul, one_mul, h, sub_self, mul_zero]
    exact hu.mul_left_cancel this

end FanoThreefolds.PanelF.Claude20261208
