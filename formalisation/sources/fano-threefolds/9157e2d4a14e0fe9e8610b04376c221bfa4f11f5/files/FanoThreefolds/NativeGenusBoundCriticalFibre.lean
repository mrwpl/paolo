import FanoThreefolds.NativeGenusBoundMixedPencil

/-! Normal derivatives from the minimal system and the rank loss
under projection from a line or a conic. The loss persists after
enlarging the space of hyperplane sections. -/

open Module

universe u v w z t a b c d f
namespace FanoThreefolds.PanelE.GenusBound.Ratio
noncomputable section

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {V : Type v} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {W : Type w} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {E : Type z} [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    {R : Type t} [CommRing R] [Algebra k R] [IsDomain R] [Algebra.FiniteType k R]

/-- A point of the curve imposes both normal conditions. The proof
also gives the exact rank of restriction of quadrics to the curve. -/
theorem critical_fibre (μ : V →ₗ[k] V →ₗ[k] W) (crit : Critical μ)
    (swap : ∀ x y, μ x y = μ y x) (r : V →ₗ[k] R) (T : W →ₗ[k] R)
    (prod : ∀ x y, T (μ x y) = r x * r y) (u : V) (one : r u = 1)
    (gen : Algebra.adjoin k (Set.range r) = ⊤) (big : 3 ≤ ringKrullDim R)
    (m : Ideal R) [m.IsMaximal] (res : (R ⧸ m) ≃ₐ[k] k)
    (I : Ideal R) [hI : I.IsPrime] (inside : I ≤ m)
    (U P : Submodule k V) (K : Submodule k W)
    (forms : ∀ x, x ∈ U ↔ r x ∈ I) (point : ∀ x, x ∈ P ↔ r x ∈ m)
    (squares : ∀ x, x ∈ K ↔ T x ∈ I)
    (e : ℕ) (pos : 1 ≤ e) (small : e ≤ 2)
    (dim : finrank k V = finrank k U + e + 1)
    (cut : finrank k W ≤ finrank k K + 2 * e + 1)
    (δ : K →ₗ[k] E) (J : Submodule k E) (rank : finrank k (E ⧸ J) ≤ 2)
    (jet : ∀ w : K, δ w ∈ J → T w ∈ m^2) :
    finrank k W = finrank k K + 2 * e + 1 ∧
    (∀ s : E, ∃ w : K, s - δ w ∈ J) ∧
    (∀ w : K, δ w ∈ J ↔ w.val ∈ mixedSpace μ U P) ∧
    ∀ w : W, w ∈ K → T w ∈ m^2 → w ∈ mixedSpace μ U P := by
  have eu : U = (I.restrictScalars k).comap r := Submodule.ext forms
  have ep : P = (m.restrictScalars k).comap r := Submodule.ext point
  have sub : U ≤ P := fun x h => (point x).mpr (inside ((forms x).mp h))
  have prime (x y) : μ x y ∈ K ↔ x ∈ U ∨ y ∈ U := by
    rw [squares,prod,forms,forms]
    exact hI.mul_mem_iff_mem_or_mem
  obtain ⟨codim,first,_⟩ := critical_jet_kernel μ crit r T prod u one gen big m res
  rw [← ep] at codim first
  have high := mixed_rank μ U P K sub prime e pos small (by omega) first
  have low : finrank k V ≤ finrank k ((I.restrictScalars k).comap r) + 3 := by
    rw [← eu]
    omega
  have mixed := mixed_at_point μ crit swap r T prod u one gen big m res I inside low
  let D := J.mkQ.comp δ
  have van (w : K) : w ∈ LinearMap.ker D ↔ δ w ∈ J := by
    rw [LinearMap.mem_ker,show D w = J.mkQ (δ w) from rfl,← LinearMap.mem_ker,J.ker_mkQ]
  have inc : (LinearMap.ker D).map K.subtype ≤ mixedSpace μ U P := by
    rintro _ ⟨w,hw,rfl⟩
    rw [eu,ep]
    exact mixed w ((squares _).mp w.property) (jet w ((van w).mp hw))
  have mono := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at mono
  have count := D.finrank_range_add_finrank_ker
  have size := (LinearMap.range D).finrank_le
  have onto : Function.Surjective D :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))
  have exactKer := Submodule.eq_of_le_of_finrank_le inc (by
    rw [Submodule.finrank_map_subtype_eq]
    omega)
  refine ⟨by omega,fun s => ?_,fun w => ?_,fun w hk hv => ?_⟩
  · obtain ⟨w,hw⟩ := onto (J.mkQ s)
    exact ⟨w,(Submodule.Quotient.eq J).mp hw.symm⟩
  · rw [← van,← exactKer]
    refine ⟨fun hw => ⟨w,hw,rfl⟩,?_⟩
    rintro ⟨v,hv,eq⟩
    exact (show v = w from Subtype.ext eq) ▸ hv
  · rw [eu,ep]
    exact mixed w ((squares _).mp hk) hv

variable {F : Type a} [AddCommGroup F] [Module k F]
    {Q : Type b} [AddCommGroup Q] [Module k Q]
    {L : Type c} [AddCommGroup L] [Module k L]
    {N : Type d} [AddCommGroup N] [Module k N]
    {H : Type f} [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- Compute the loss in a possibly larger system H. The only
comparison with H is by the vanishing of first jets on the curve.
In particular no minimality hypothesis is imposed on H. -/
theorem mixedPencil_loss (A : Q →ₗ[k] F →ₗ[k] E) (B : Q →ₗ[k] N →ₗ[k] L)
    (r : V →ₗ[k] L) (μ : V →ₗ[k] V →ₗ[k] W) (K : Submodule k W) (δ : K →ₗ[k] E)
    (inj : ∀ d : Q, d ≠ 0 → Function.Injective (A d))
    (onto : Function.Surjective r) (prime : ∀ u v, r u = 0 → μ u v ∈ K)
    (fibre : MixedPencil A B r μ K δ)
    (x y : Q) (xn : x ≠ 0) (yn : y ∉ Submodule.span k {x})
    (e : ℕ) (cut : finrank k W = finrank k K + 2 * e + 1)
    (ν : W →ₗ[k] H) (M : Submodule k H)
    (van : ∀ w, ν w ∈ M → w ∈ K)
    (jet : ∀ d : Q, d ≠ 0 → ∀ w, ν w ∈ M →
      w ∈ mixedSpace μ (LinearMap.ker r) ((LinearMap.range (B d)).comap r)) :
    finrank k M + (2 * e + 1) + finrank k E ≤ finrank k H := by
  have sur := mixedPencil_surjective A B r μ K δ inj onto prime fibre x y xn yn
  have shift (c : k) : y - c • x ≠ 0 := by
    intro eq
    exact yn (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp eq).symm⟩)
  let h := M.mkQ.comp ν
  have sub : LinearMap.ker h ≤ (LinearMap.ker δ).map K.subtype := by
    intro w hw
    have hm : ν w ∈ M := by
      rw [← M.ker_mkQ,LinearMap.mem_ker]
      exact LinearMap.mem_ker.mp hw
    let a : K := ⟨w,van w hm⟩
    refine ⟨a,LinearMap.mem_ker.mpr ?_,rfl⟩
    apply pencil_detect (A y) (A x) (inj x xn) (fun c => by
      rw [← map_smul,← map_sub]
      exact inj _ (shift c))
    intro c
    rw [← map_smul,← map_sub]
    exact ((fibre _ (shift c)).2 a).mpr (jet _ (shift c) _ hm)
  have mono := Submodule.finrank_mono sub
  rw [Submodule.finrank_map_subtype_eq] at mono
  have rh := h.finrank_range_add_finrank_ker
  have rd := δ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at rd
  have q := M.finrank_quotient_add_finrank
  have size := (LinearMap.range h).finrank_le
  omega

end
end FanoThreefolds.PanelE.GenusBound.Ratio
