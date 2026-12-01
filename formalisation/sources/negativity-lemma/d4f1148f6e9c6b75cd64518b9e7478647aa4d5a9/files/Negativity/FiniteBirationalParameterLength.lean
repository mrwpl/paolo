import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.RingTheory.Length
import Negativity.FiniteLengthEndomorphism
import Negativity.FiniteBirationalDefect
import Negativity.ArtinianLengthBranches

/-! The parameter-quotient map in a finite birational defect sequence. -/

noncomputable section

namespace Negativity


universe u v w

variable {R : Type u} [CommRing R]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type w} [AddCommGroup B] [Module R B]

/-- The map from `A/tA` to `B/tB` induced by a linear inclusion. -/
def parameterQuotientMap (i : A →ₗ[R] B) (t : R) :
    (A ⧸ ((LinearMap.lsmul R A) t).range) →ₗ[R]
      (B ⧸ ((LinearMap.lsmul R B) t).range) := by
  apply Submodule.mapQ _ _ i
  intro a ha
  obtain ⟨a₀, rfl⟩ := ha
  exact ⟨i a₀, by simp [LinearMap.lsmul_apply]⟩

@[simp]
theorem parameterQuotientMap_mk
    (i : A →ₗ[R] B) (t : R) (a : A) :
    parameterQuotientMap i t
      (((LinearMap.lsmul R A) t).range.mkQ a) =
      ((LinearMap.lsmul R B) t).range.mkQ (i a) := by
  rfl

/-- The map from `B/tB` to the parameter quotient of the defect module. -/
def parameterDefectQuotientMap (i : A →ₗ[R] B) (t : R) :
    (B ⧸ ((LinearMap.lsmul R B) t).range) →ₗ[R]
      ((B ⧸ i.range) ⧸ ((LinearMap.lsmul R (B ⧸ i.range)) t).range) := by
  apply Submodule.mapQ _ _ i.range.mkQ
  intro b hb
  obtain ⟨b₀, rfl⟩ := hb
  exact ⟨i.range.mkQ b₀, by simp [LinearMap.lsmul_apply]⟩

@[simp]
theorem parameterDefectQuotientMap_mk
    (i : A →ₗ[R] B) (t : R) (b : B) :
    parameterDefectQuotientMap i t
      (((LinearMap.lsmul R B) t).range.mkQ b) =
      ((LinearMap.lsmul R (B ⧸ i.range)) t).range.mkQ (i.range.mkQ b) := by
  rfl

theorem parameterDefectQuotientMap_surjective
    (i : A →ₗ[R] B) (t : R) :
    Function.Surjective (parameterDefectQuotientMap i t) := by
  intro q
  obtain ⟨q, rfl⟩ :=
    ((LinearMap.lsmul R (B ⧸ i.range)) t).range.mkQ_surjective q
  obtain ⟨b, rfl⟩ := i.range.mkQ_surjective q
  exact ⟨_, parameterDefectQuotientMap_mk i t b⟩

theorem parameterQuotientMap_exact_defect
    (i : A →ₗ[R] B) (t : R) :
    Function.Exact (parameterQuotientMap i t)
      (parameterDefectQuotientMap i t) := by
  rw [LinearMap.exact_iff]
  ext q
  constructor
  · intro hq
    obtain ⟨b, rfl⟩ := ((LinearMap.lsmul R B) t).range.mkQ_surjective q
    have hmem : i.range.mkQ b ∈
        ((LinearMap.lsmul R (B ⧸ i.range)) t).range := by
      rw [← Submodule.ker_mkQ (p := ((LinearMap.lsmul R (B ⧸ i.range)) t).range),
        LinearMap.mem_ker]
      simpa only [parameterDefectQuotientMap_mk] using (LinearMap.mem_ker.mp hq)
    obtain ⟨q₀, hq₀⟩ := hmem
    obtain ⟨b₀, rfl⟩ := i.range.mkQ_surjective q₀
    have hbi : b - t • b₀ ∈ i.range := by
      rw [← Submodule.ker_mkQ (p := i.range), LinearMap.mem_ker]
      simpa only [map_sub, map_smul, LinearMap.lsmul_apply, sub_eq_zero]
        using hq₀.symm
    obtain ⟨a, ha⟩ := hbi
    refine ⟨((LinearMap.lsmul R A) t).range.mkQ a, ?_⟩
    rw [parameterQuotientMap_mk, ha]
    have ht : ((LinearMap.lsmul R B) t).range.mkQ (t • b₀) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨b₀, rfl⟩
    simpa only [map_sub, ht, sub_zero]
  · rintro ⟨a, rfl⟩
    obtain ⟨a, rfl⟩ := ((LinearMap.lsmul R A) t).range.mkQ_surjective a
    rw [LinearMap.mem_ker]
    rw [parameterQuotientMap_mk, parameterDefectQuotientMap_mk]
    have hi0 : i.range.mkQ (i a) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨a, rfl⟩
    rw [hi0, map_zero]

/-- The connecting homomorphism from the kernel on the finite defect to
`A/tA` in the parameter multiplication snake diagram. -/
def defectConnectingMap (i : A →ₗ[R] B) (hi : Function.Injective i) (t : R) :
    ((LinearMap.lsmul R (B ⧸ i.range)) t).ker →ₗ[R]
      (A ⧸ ((LinearMap.lsmul R A) t).range) := by
  let a := (LinearMap.lsmul R A) t
  let b := (LinearMap.lsmul R B) t
  let c := (LinearMap.lsmul R (B ⧸ i.range)) t
  let q := i.range.mkQ
  have h₁ : i.comp a = b.comp i := by
    ext x
    simp [a, b, LinearMap.lsmul_apply]
  have h₂ : q.comp b = c.comp q := by
    ext x
    simp [q, b, c, LinearMap.lsmul_apply]
  exact SnakeLemma.δ' a b c i q
    (LinearMap.exact_map_mkQ_range i) i q
    (LinearMap.exact_map_mkQ_range i) h₁ h₂
    c.ker.subtype (LinearMap.exact_subtype_ker_map c)
    a.range.mkQ (LinearMap.exact_map_mkQ_range a)
    i.range.mkQ_surjective hi

theorem defectConnectingMap_exact
    (i : A →ₗ[R] B) (hi : Function.Injective i) (t : R) :
    Function.Exact (defectConnectingMap i hi t)
      (parameterQuotientMap i t) := by
  let a := (LinearMap.lsmul R A) t
  let b := (LinearMap.lsmul R B) t
  let c := (LinearMap.lsmul R (B ⧸ i.range)) t
  let q := i.range.mkQ
  have h₁ : i.comp a = b.comp i := by
    ext x
    simp [a, b, LinearMap.lsmul_apply]
  have h₂ : q.comp b = c.comp q := by
    ext x
    simp [q, b, c, LinearMap.lsmul_apply]
  have hG : (parameterQuotientMap i t).comp a.range.mkQ =
      b.range.mkQ.comp i := by
    ext x
    rfl
  change Function.Exact
    (SnakeLemma.δ' a b c i q (LinearMap.exact_map_mkQ_range i)
      i q (LinearMap.exact_map_mkQ_range i) h₁ h₂
      c.ker.subtype (LinearMap.exact_subtype_ker_map c)
      a.range.mkQ (LinearMap.exact_map_mkQ_range a)
      i.range.mkQ_surjective hi)
    (parameterQuotientMap i t)
  exact SnakeLemma.exact_δ'_left a b c i q
    (LinearMap.exact_map_mkQ_range i) i q
    (LinearMap.exact_map_mkQ_range i) h₁ h₂
    c.ker.subtype (LinearMap.exact_subtype_ker_map c)
    a.range.mkQ (LinearMap.exact_map_mkQ_range a)
    b.range.mkQ (LinearMap.exact_map_mkQ_range b)
    i.range.mkQ_surjective hi (parameterQuotientMap i t) hG
    a.range.mkQ_surjective

/-- If multiplication by `t` is injective on `B`, the connecting map from
the defect kernel into `A/tA` is injective. -/
theorem defectConnectingMap_injective
    (i : A →ₗ[R] B) (hi : Function.Injective i) (t : R)
    (htB : Function.Injective ((LinearMap.lsmul R B) t)) :
    Function.Injective (defectConnectingMap i hi t) := by
  let a := (LinearMap.lsmul R A) t
  let b := (LinearMap.lsmul R B) t
  let c := (LinearMap.lsmul R (B ⧸ i.range)) t
  let q := i.range.mkQ
  have h₁ : i.comp a = b.comp i := by
    ext x
    simp [a, b, LinearMap.lsmul_apply]
  have h₂ : q.comp b = c.comp q := by
    ext x
    simp [q, b, c, LinearMap.lsmul_apply]
  let F : b.ker →ₗ[R] c.ker :=
    (q.comp b.ker.subtype).codRestrict c.ker (by
      intro x
      rw [LinearMap.mem_ker]
      change c (q (x : B)) = 0
      rw [← LinearMap.comp_apply, ← h₂, LinearMap.comp_apply,
        (LinearMap.mem_ker.mp x.property), map_zero])
  have hF : q.comp b.ker.subtype = c.ker.subtype.comp F := by
    ext x
    rfl
  have he : Function.Exact F (defectConnectingMap i hi t) := by
    change Function.Exact F
      (SnakeLemma.δ' a b c i q (LinearMap.exact_map_mkQ_range i)
        i q (LinearMap.exact_map_mkQ_range i) h₁ h₂
        c.ker.subtype (LinearMap.exact_subtype_ker_map c)
        a.range.mkQ (LinearMap.exact_map_mkQ_range a)
        i.range.mkQ_surjective hi)
    exact SnakeLemma.exact_δ'_right a b c i q
      (LinearMap.exact_map_mkQ_range i) i q
      (LinearMap.exact_map_mkQ_range i) h₁ h₂
      b.ker.subtype (LinearMap.exact_subtype_ker_map b)
      c.ker.subtype (LinearMap.exact_subtype_ker_map c)
      a.range.mkQ (LinearMap.exact_map_mkQ_range a)
      i.range.mkQ_surjective hi F hF
      (Submodule.subtype_injective _)
  have hF0 : F = 0 := by
    ext x
    have hx : (x : B) = 0 :=
      htB (by simpa [b] using (LinearMap.mem_ker.mp x.property))
    have : x = 0 := Subtype.ext hx
    subst x
    simp
  have hker := LinearMap.exact_iff.mp he
  rw [hF0] at hker
  simp only [LinearMap.range_zero] at hker
  exact LinearMap.ker_eq_bot.mp hker

/-- Multiplication by a nonzero parameter has the same quotient length on
two modules differing by a finite-length defect, provided it is injective
on the larger module. -/
theorem parameterQuotient_length_eq_of_finiteDefect
    (i : A →ₗ[R] B) (hi : Function.Injective i) (t : R)
    (htB : Function.Injective ((LinearMap.lsmul R B) t))
    (hfinite : IsFiniteLength R (B ⧸ i.range)) :
    Module.length R (A ⧸ ((LinearMap.lsmul R A) t).range) =
      Module.length R (B ⧸ ((LinearMap.lsmul R B) t).range) := by
  let c := (LinearMap.lsmul R (B ⧸ i.range)) t
  let δ := defectConnectingMap i hi t
  let G := parameterQuotientMap i t
  let H := parameterDefectQuotientMap i t
  have hex₁ : Function.Exact δ G.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    exact LinearMap.exact_iff.mp (defectConnectingMap_exact i hi t)
  have hex₂ : Function.Exact G.range.subtype H := by
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact LinearMap.exact_iff.mp (parameterQuotientMap_exact_defect i t)
  have h₁ : Module.length R (A ⧸ ((LinearMap.lsmul R A) t).range) =
      Module.length R c.ker + Module.length R G.range := by
    exact Module.length_eq_add_of_exact δ G.rangeRestrict
      (defectConnectingMap_injective i hi t htB) G.surjective_rangeRestrict hex₁
  have h₂ : Module.length R (B ⧸ ((LinearMap.lsmul R B) t).range) =
      Module.length R G.range + Module.length R ((B ⧸ i.range) ⧸ c.range) := by
    exact Module.length_eq_add_of_exact G.range.subtype H
      (Submodule.subtype_injective _) (parameterDefectQuotientMap_surjective i t) hex₂
  have hK : Module.length R c.ker =
      Module.length R ((B ⧸ i.range) ⧸ c.range) :=
    finiteLength_ker_eq_coker hfinite c
  calc
    Module.length R (A ⧸ ((LinearMap.lsmul R A) t).range)
        = Module.length R c.ker + Module.length R G.range := h₁
    _ = Module.length R G.range + Module.length R ((B ⧸ i.range) ⧸ c.range) := by
        rw [hK, add_comm]
    _ = Module.length R (B ⧸ ((LinearMap.lsmul R B) t).range) := h₂.symm

/-- The Cartier-parameter length equality for a finite birational extension
of a one-dimensional Noetherian domain. -/
theorem finiteSubalgebra_parameterQuotient_length_eq
    {K : Type w} [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B]
    {t : R} (ht : t ≠ 0) :
    Module.length R (R ⧸ ((LinearMap.lsmul R R) t).range) =
      Module.length R (B ⧸ ((LinearMap.lsmul R B) t).range) := by
  let i := Algebra.linearMap R B
  have hi : Function.Injective i := by
    intro x y hxy
    apply FaithfulSMul.algebraMap_injective R K
    have h := congrArg (fun z : B => (z : K)) hxy
    simpa only [i, Algebra.linearMap_apply, Subalgebra.coe_algebraMap] using h
  have htB : Function.Injective ((LinearMap.lsmul R B) t) := by
    intro x y hxy
    apply Subtype.ext
    have h := congrArg (fun z : B => (z : K)) hxy
    have htm : algebraMap R K t ≠ 0 :=
      by simpa using (FaithfulSMul.algebraMap_injective R K).ne ht
    apply mul_left_cancel₀ htm
    simpa only [LinearMap.lsmul_apply, Algebra.smul_def,
      Subalgebra.coe_mul, Subalgebra.coe_algebraMap] using h
  exact parameterQuotient_length_eq_of_finiteDefect i hi t htB
    (finiteSubalgebra_defect_finiteLength B)

/-- The quotient of a finite birational algebra by a nonzero parameter is
Artinian, even when the base curve is singular. -/
theorem finiteSubalgebra_parameterQuotient_isArtinian
    {K : Type w} [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B]
    {t : R} (ht : t ≠ 0) :
    IsArtinianRing (B ⧸ Ideal.span {(algebraMap R B) t}) := by
  let Q := B ⧸ Ideal.span {(algebraMap R B) t}
  have hzero : Module.IsTorsionBy R Q t := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change t • (Submodule.Quotient.mk b : Q) = 0
    rw [← Submodule.Quotient.mk_smul]
    apply (Submodule.Quotient.mk_eq_zero (Ideal.span {(algebraMap R B) t})).mpr
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right b _ (Ideal.subset_span (Set.mem_singleton _))
  have hlen : IsFiniteLength R Q :=
    finiteLength_of_finite_of_annihilated (mem_nonZeroDivisors_of_ne_zero ht) hzero
  exact isArtinian_of_tower R (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen).2

/-- The parameter-multiplication range is exactly the principal ideal,
viewed as a module over the base ring. -/
theorem parameterRange_eq_principalIdeal
    {S : Type w} [CommRing S] [Algebra R S] (t : R) :
    ((LinearMap.lsmul R S) t).range =
      (Ideal.span {(algebraMap R S) t}).restrictScalars R := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    change t • x ∈ Ideal.span {(algebraMap R S) t}
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right x _ (Ideal.subset_span (Set.mem_singleton _))
  · intro hs
    obtain ⟨x, hx⟩ := (Ideal.mem_span_singleton').mp hs
    refine ⟨x, ?_⟩
    change t • x = s
    rw [Algebra.smul_def, mul_comm]
    exact hx

theorem finiteSubalgebra_parameterIdeal_length_eq
    {K : Type w} [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B]
    {t : R} (ht : t ≠ 0) :
    Module.length R (R ⧸ Ideal.span {t}) =
      Module.length R (B ⧸ Ideal.span {(algebraMap R B) t}) := by
  have h := finiteSubalgebra_parameterQuotient_length_eq B ht
  rw [parameterRange_eq_principalIdeal, parameterRange_eq_principalIdeal] at h
  exact h

/-- The local Cartier parameter length equals a residue-weighted sum of
the Artinian local factors of the finite birational quotient. -/
theorem finiteSubalgebra_parameterIdeal_branch_length
    {K : Type w} [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [IsLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B]
    {t : R} (ht : t ≠ 0) :
    let Q := B ⧸ Ideal.span {(algebraMap R B) t}
    letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
    letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
    Module.length R (R ⧸ Ideal.span {t}) =
      ∑ p : PrimeSpectrum Q,
        letI : IsLocalHom (algebraMap R (Localization.AtPrime p.asIdeal)) :=
          finiteArtinianAlgebra_localBranches p
        Module.length (Localization.AtPrime p.asIdeal)
          (Localization.AtPrime p.asIdeal) *
        Module.length (IsLocalRing.ResidueField R)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal)) := by
  intro Q
  letI : IsArtinianRing Q := finiteSubalgebra_parameterQuotient_isArtinian B ht
  letI : Fintype (PrimeSpectrum Q) := Fintype.ofFinite _
  rw [finiteSubalgebra_parameterIdeal_length_eq B ht]
  exact artinianAlgebra_length_eq_weighted_localizations
    (fun p => finiteArtinianAlgebra_localBranches p)

end Negativity
