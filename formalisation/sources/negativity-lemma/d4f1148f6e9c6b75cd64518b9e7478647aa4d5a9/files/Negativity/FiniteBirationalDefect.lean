import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Finiteness.Defs

/-! A common-denominator lemma for a finite birational algebra. -/

noncomputable section

namespace Negativity

universe u v

/-- A finite subalgebra of the fraction field has one nonzero common denominator.
This is the first local step toward finite length of the normalization defect. -/
theorem finiteSubalgebra_commonDenominator
    {R : Type u} {K : Type v}
    [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B] :
    ∃ d : R, d ≠ 0 ∧ ∀ b : B, (d • (b : K)) ∈ (algebraMap R K).range := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := B)
  obtain ⟨d, hd⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
      (fun i : Fin n => (g i : K))
  let N : Submodule R B :=
    { carrier := {b | ((d : R) • (b : K)) ∈ (algebraMap R K).range}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change ((d : R) • ((x + y : B) : K)) ∈ (algebraMap R K).range
        simpa only [Subalgebra.coe_add, smul_add] using (algebraMap R K).range.add_mem hx hy
      smul_mem' := by
        intro r x hx
        change ((d : R) • ((r • x : B) : K)) ∈ (algebraMap R K).range
        rw [Subalgebra.coe_smul, smul_comm]
        rcases hx with ⟨a, ha⟩
        refine ⟨r * a, ?_⟩
        rw [map_mul, ha]
        exact (Algebra.smul_def r (d • (x : K))).symm }
  have hgen : Submodule.span R (Set.range g) ≤ N := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hd i
  have hN : N = ⊤ := top_unique (hg ▸ hgen)
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, ?_⟩
  intro b
  have hb : b ∈ N := hN.symm ▸ (Submodule.mem_top : b ∈ (⊤ : Submodule R B))
  exact hb

/-- A finite module annihilated by a nonzero divisor over a one-dimensional
Noetherian ring has finite composition length. -/
theorem finiteLength_of_finite_of_annihilated
    {R : Type u} {M : Type v}
    [CommRing R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    {d : R} (hd : d ∈ nonZeroDivisors R)
    (hzero : Module.IsTorsionBy R M d) :
    IsFiniteLength R M := by
  let P := R ⧸ Ideal.span {d}
  letI : Module P M := hzero.module
  letI : Module.Finite P M := Module.Finite.of_restrictScalars_finite R P M
  haveI : IsNoetherianRing P := inferInstance
  haveI : Ring.KrullDimLE 0 P := by
    rw [Ring.KrullDimLE, Order.krullDimLE_iff,
      ← ENat.WithBot.add_le_add_one_right_iff, Nat.cast_zero, zero_add]
    exact (ringKrullDim_quotient_succ_le_of_nonZeroDivisor hd).trans
      (Order.KrullDimLE.krullDim_le)
  haveI : IsArtinianRing P :=
    isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr ⟨inferInstance, inferInstance⟩
  haveI : IsArtinian P M := inferInstance
  haveI : IsArtinian R M :=
    isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := .span {d}))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-- The finite birational defect `B/R` has finite length in dimension one.
This applies to local normalization rings once their finiteness is established. -/
theorem finiteSubalgebra_defect_finiteLength
    {R : Type u} {K : Type v}
    [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (B : Subalgebra R K) [Module.Finite R B] :
    IsFiniteLength R (B ⧸ (Algebra.linearMap R B).range) := by
  obtain ⟨d, hd, hden⟩ := finiteSubalgebra_commonDenominator B
  have hzero : Module.IsTorsionBy R
      (B ⧸ (Algebra.linearMap R B).range) d := by
    apply (Module.isTorsionBy_quotient_iff (Algebra.linearMap R B).range d).mpr
    intro b
    obtain ⟨a, ha⟩ := hden b
    change d • b ∈ (Algebra.linearMap R B).range
    refine ⟨a, ?_⟩
    apply Subtype.ext
    simpa only [Algebra.linearMap_apply, Subalgebra.coe_smul,
      Subalgebra.coe_algebraMap] using ha
  exact finiteLength_of_finite_of_annihilated
    (mem_nonZeroDivisors_of_ne_zero hd) hzero

end Negativity
