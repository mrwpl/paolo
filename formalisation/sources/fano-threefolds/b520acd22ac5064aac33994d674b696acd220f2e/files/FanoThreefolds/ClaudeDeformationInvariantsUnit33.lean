import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.SetTheory.Cardinal.ENat

/-!
# Unit33: the dimension of a space of numerical curve classes equals the integral rank

Pure linear algebra used for the Picard-number part.  Let `ι` index curves, `G` an abelian group
(the integral Picard group) and `e i : G →+ ℤ` the degree on the curve `i`, jointly injective
(numerically trivial Picard classes are trivial).  If `W` is the common kernel of all real degree
forms on `ι →₀ ℝ`, then `dim_ℝ ((ι →₀ ℝ) ⧸ W) = rank_ℤ G` in `ℕ∞`.
-/

namespace FanoThreefolds.PanelF.Claude20261208

open Module Cardinal

section RankAlgebra

variable {ι G : Type*} [AddCommGroup G] (e : ι → G →+ ℤ)

/-- The real-linear degree form of a class `g` on real combinations of curves. -/
noncomputable def degForm₃₃ (g : G) : (ι →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => ((e i g : ℤ) : ℝ))

theorem degForm₃₃_single (g : G) (i : ι) (r : ℝ) :
    degForm₃₃ e g (Finsupp.single i r) = r * (e i g : ℝ) := by
  simp [degForm₃₃, Finsupp.linearCombination_single, smul_eq_mul]

theorem degForm₃₃_add (g h : G) :
    degForm₃₃ e (g + h) = degForm₃₃ e g + degForm₃₃ e h := by
  apply Finsupp.lhom_ext
  intro i r
  simp [degForm₃₃_single, mul_add]

theorem natCast_le_rank_of_linearIndependent₃₃ {R M : Type*} [Ring R] [Nontrivial R]
    [AddCommGroup M] [Module R M] {n : ℕ} {v : Fin n → M} (hv : LinearIndependent R v) :
    (n : Cardinal) ≤ Module.rank R M := by
  simpa using hv.cardinal_lift_le_rank

theorem exists_linearIndependent_fin_of_natCast_le_rank₃₃ {R M : Type*} [Ring R]
    [Nontrivial R] [AddCommGroup M] [Module R M] {n : ℕ}
    (h : (n : Cardinal) ≤ Module.rank R M) : ∃ v : Fin n → M, LinearIndependent R v := by
  classical
  by_contra hne
  push_neg at hne
  cases n with
  | zero => exact hne Fin.elim0 linearIndependent_empty_type
  | succ m =>
    have hle : Module.rank R M ≤ m := by
      apply rank_le
      intro s hs
      by_contra hlt
      push_neg at hlt
      have hcard : m + 1 ≤ Fintype.card s := by simpa using hlt
      let emb : Fin (m + 1) ↪ s :=
        (Fin.castLEEmb hcard).trans (Fintype.equivFin s).symm.toEmbedding
      exact hne (fun j => (emb j : M)) (hs.comp emb emb.injective)
    have := h.trans hle
    norm_cast at this
    omega

variable (W : Submodule ℝ (ι →₀ ℝ))

theorem le_ker_degForm₃₃ (hW : ∀ z, z ∈ W ↔ ∀ g : G, degForm₃₃ e g z = 0) (g : G) :
    W ≤ LinearMap.ker (degForm₃₃ e g) := fun z hz => (hW z).1 hz g

/-- Lower bound: `n` integrally independent classes give `n` real dimensions. -/
theorem natCast_le_rank_quot₃₃ (inj : ∀ g : G, (∀ i, e i g = 0) → g = 0)
    (hW : ∀ z, z ∈ W ↔ ∀ g : G, degForm₃₃ e g z = 0)
    {n : ℕ} (g : Fin n → G) (hg : LinearIndependent ℤ g) :
    (n : Cardinal) ≤ Module.rank ℝ ((ι →₀ ℝ) ⧸ W) := by
  classical
  let ψ : Fin n → (((ι →₀ ℝ) ⧸ W) →ₗ[ℝ] ℝ) := fun j =>
    W.liftQ (degForm₃₃ e (g j)) (le_ker_degForm₃₃ e W hW (g j))
  let Ψ : ((ι →₀ ℝ) ⧸ W) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi ψ
  have hΨ : ∀ i, Ψ (W.mkQ (Finsupp.single i 1)) = fun j => (e i (g j) : ℝ) := by
    intro i
    funext j
    simp [Ψ, ψ, degForm₃₃_single]
  -- the integral vectors of degrees are rationally independent
  let T : G →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun x i => (e i x : ℚ)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro m x; funext i; simp }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply inj
    intro i
    have := congrFun hx i
    simpa [T] using this
  have hvQ : LinearIndependent ℚ (T ∘ g) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (hg.map' T hker)
  have surj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨a, ha, hmap⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    have hzero : ∀ x, a (Ψ x) = 0 := by
      intro x
      have hm : a (Ψ x) ∈ (LinearMap.range Ψ).map a :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self Ψ x)
      rw [hmap] at hm
      simpa using hm
    let α : Fin n → ℝ := fun j => a (fun k => if j = k then 1 else 0)
    have ha_apply : ∀ v : Fin n → ℝ, a v = ∑ j, v j * α j := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ a v]
      simp [α, smul_eq_mul]
    have hα : α ≠ 0 := by
      intro h0
      apply ha
      refine LinearMap.ext fun v => ?_
      rw [ha_apply v]
      simp [show ∀ j, α j = 0 from fun j => congrFun h0 j]
    obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hα
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ hj0
    have rel : ∀ i, ∑ j, (e i (g j) : ℝ) * α j = 0 := by
      intro i
      have := hzero (W.mkQ (Finsupp.single i 1))
      rw [hΨ i, ha_apply] at this
      exact this
    have relQ : ∑ j, f (α j) • (T ∘ g) j = 0 := by
      funext i
      have h1 := congrArg f (rel i)
      rw [map_sum, map_zero] at h1
      have h2 : ∀ j, f ((e i (g j) : ℝ) * α j) = (e i (g j) : ℚ) * f (α j) := by
        intro j
        have : (e i (g j) : ℝ) * α j = ((e i (g j) : ℤ) : ℚ) • α j := by
          rw [Rat.smul_def, Rat.cast_intCast]
        rw [this, map_smul, smul_eq_mul]
      simp only [h2] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply]
      simpa [T, mul_comm] using h1
    have := Fintype.linearIndependent_iff.1 hvQ (fun j => f (α j)) relQ j0
    rw [hf] at this
    exact one_ne_zero this
  have hle := LinearMap.lift_rank_le_of_surjective Ψ surj
  simpa [rank_fin_fun] using hle

/-- Upper bound: `n` real dimensions give `n` integrally independent classes. -/
theorem exists_linearIndependent_of_quot₃₃
    (hW : ∀ z, z ∈ W ↔ ∀ g : G, degForm₃₃ e g z = 0)
    {n : ℕ} (z : Fin n → (ι →₀ ℝ) ⧸ W) (hz : LinearIndependent ℝ z) :
    ∃ g : Fin n → G, LinearIndependent ℤ g := by
  classical
  let L : (Fin n → ℝ) →ₗ[ℝ] ((ι →₀ ℝ) ⧸ W) := Fintype.linearCombination ℝ z
  have hL : ∀ u, L u = 0 → u = 0 := by
    intro u hu
    funext j
    exact Fintype.linearIndependent_iff.1 hz u
      (by simpa [L, Fintype.linearCombination_apply] using hu) j
  let F₀ : G → Module.Dual ℝ (Fin n → ℝ) := fun g =>
    (W.liftQ (degForm₃₃ e g) (le_ker_degForm₃₃ e W hW g)).comp L
  have hF₀ : ∀ (g : G) (u : Fin n → ℝ) (y : ι →₀ ℝ), W.mkQ y = L u →
      F₀ g u = degForm₃₃ e g y := by
    intro g u y hy
    simp only [F₀, LinearMap.comp_apply, ← hy, Submodule.mkQ_apply, Submodule.liftQ_apply]
  let F : G →+ Module.Dual ℝ (Fin n → ℝ) :=
    AddMonoidHom.mk' F₀ (by
      intro g h
      refine LinearMap.ext fun u => ?_
      obtain ⟨y, hy⟩ := W.mkQ_surjective (L u)
      rw [LinearMap.add_apply, hF₀ _ u y hy, hF₀ _ u y hy, hF₀ _ u y hy, degForm₃₃_add,
        LinearMap.add_apply])
  let S : Set (Module.Dual ℝ (Fin n → ℝ)) := Set.range F
  have hspan : Submodule.span ℝ S = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro u hu
    obtain ⟨y, hy⟩ := W.mkQ_surjective (L u)
    have hyW : y ∉ W := by
      intro hyW
      apply hu
      apply hL
      rw [← hy]
      exact (Submodule.Quotient.mk_eq_zero W).2 hyW
    rw [hW] at hyW
    push_neg at hyW
    obtain ⟨g, hg⟩ := hyW
    exact ⟨F g, ⟨g, rfl⟩, by
      change F₀ g u ≠ 0
      rw [hF₀ g u y hy]
      exact hg⟩
  obtain ⟨h, hS, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hm : Module.finrank ℝ (Submodule.span ℝ S) = n := by
    rw [hspan, finrank_top, Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  let c : Fin n → Fin (Module.finrank ℝ (Submodule.span ℝ S)) := Fin.cast hm.symm
  have hc : Function.Injective c := Fin.cast_injective _
  let g : Fin n → G := fun j => (hS (c j)).choose
  have hg : ∀ j, F (g j) = h (c j) := fun j => (hS (c j)).choose_spec
  refine ⟨g, ?_⟩
  have hR : LinearIndependent ℝ (h ∘ c) := hli.comp c hc
  have hZ : LinearIndependent ℤ (h ∘ c) := hR.restrict_scalars' ℤ
  have heq : (F.toIntLinearMap : G →ₗ[ℤ] Module.Dual ℝ (Fin n → ℝ)) ∘ g = h ∘ c := by
    funext j
    exact hg j
  rw [← heq] at hZ
  exact LinearIndependent.of_comp _ hZ

/-- **Dimension of numerical classes = integral rank.** -/
theorem toENat_rank_quot_eq₃₃ (inj : ∀ g : G, (∀ i, e i g = 0) → g = 0)
    (hW : ∀ z, z ∈ W ↔ ∀ g : G, degForm₃₃ e g z = 0) :
    (Module.rank ℝ ((ι →₀ ℝ) ⧸ W)).toENat = (Module.rank ℤ G).toENat := by
  apply le_antisymm
  · rw [← ENat.forall_natCast_le_iff_le]
    intro n hn
    rw [Cardinal.natCast_le_toENat] at hn ⊢
    obtain ⟨z, hz⟩ := exists_linearIndependent_fin_of_natCast_le_rank₃₃ hn
    obtain ⟨g, hg⟩ := exists_linearIndependent_of_quot₃₃ e W hW z hz
    exact natCast_le_rank_of_linearIndependent₃₃ hg
  · rw [← ENat.forall_natCast_le_iff_le]
    intro n hn
    rw [Cardinal.natCast_le_toENat] at hn ⊢
    obtain ⟨g, hg⟩ := exists_linearIndependent_fin_of_natCast_le_rank₃₃ hn
    exact natCast_le_rank_quot₃₃ e W inj hW g hg

end RankAlgebra

end FanoThreefolds.PanelF.Claude20261208
