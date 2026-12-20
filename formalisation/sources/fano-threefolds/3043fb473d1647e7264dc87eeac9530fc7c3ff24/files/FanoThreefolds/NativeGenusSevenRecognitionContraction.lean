import FanoThreefolds.NativeGenusBoundDerivativePencil
import FanoThreefolds.NativeGenusBoundWedgeProduct

/-! A pencil of scalar contractions of a symmetric cubic cannot consist
entirely of forms of rank at least two. -/

open Module

universe u v w
namespace FanoThreefolds.PanelE.GenusSevenRecognition

variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [AddCommGroup V] [Module k V]

theorem proportional_minor (B : A →ₗ[k] Dual k A)
    (rank : finrank k (LinearMap.range B) ≤ 1) [FiniteDimensional k A]
    (x y z t : A) : B x z * B y t = B y z * B x t := by
  by_cases h : B x = 0
  · simp [h]
  have inc : Submodule.span k {B x} ≤ LinearMap.range B :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_range_self B x)
  have eq := Submodule.eq_of_le_of_finrank_le inc
    (by rw [finrank_span_singleton h]; exact rank)
  have mem : B y ∈ Submodule.span k {B x} := eq.ge (LinearMap.mem_range_self B y)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  rw [← hc,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

variable [FiniteDimensional k A]

private theorem radical_eq {D : A →ₗ[k] V}
    (low : finrank k (LinearMap.range D) ≤ 2)
    (M : A →ₗ[k] A →ₗ[k] Dual k A)
    (sym : ∀ x y z, M x y z = M z y x)
    (flip : ∀ x y, M x y = M y x)
    (kill : ∀ a, D a = 0 → M a = 0)
    (large : ∀ a, D a ≠ 0 → 2 ≤ finrank k (LinearMap.range (M a)))
    (a : A) (ha : D a ≠ 0) :
    LinearMap.range (M a) = (LinearMap.ker D).dualAnnihilator ∧
    LinearMap.ker (M a) = LinearMap.ker D := by
  have sub : LinearMap.range (M a) ≤ (LinearMap.ker D).dualAnnihilator := by
    rintro _ ⟨x,rfl⟩
    apply ((LinearMap.ker D).mem_dualAnnihilator _).mpr
    intro t ht
    rw [sym,kill t ht]
    rfl
  have ker : LinearMap.ker D ≤ LinearMap.ker (M a) := by
    intro t ht
    apply LinearMap.mem_ker.mpr
    rw [flip,kill t ht]
    rfl
  have r := D.finrank_range_add_finrank_ker
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker D)
  have s := (M a).finrank_range_add_finrank_ker
  have h := large a ha
  exact ⟨Submodule.eq_of_le_of_finrank_le sub (by omega),
    (Submodule.eq_of_le_of_finrank_le ker (by omega)).symm⟩

/-- The linears acting on a cubic cannot have just two independent
contractions if every nonzero contraction has rank at least two. -/
theorem contraction_zero [IsAlgClosed k] (D : A →ₗ[k] V)
    (low : finrank k (LinearMap.range D) ≤ 2)
    (M : A →ₗ[k] A →ₗ[k] Dual k A)
    (sym : ∀ x y z, M x y z = M z y x)
    (flip : ∀ x y, M x y = M y x)
    (kill : ∀ a, D a = 0 → M a = 0)
    (large : ∀ a, D a ≠ 0 → 2 ≤ finrank k (LinearMap.range (M a))) :
    ∀ a, D a = 0 := by
  intro a
  by_contra ha
  let E := LinearMap.range (M a)
  have hi : 2 ≤ finrank k E := large a ha
  have eq := radical_eq low M sym flip kill large
  have ea := eq a ha
  have high : 2 ≤ finrank k (LinearMap.range D) := by
    have r := D.finrank_range_add_finrank_ker
    have s := (M a).finrank_range_add_finrank_ker
    rw [ea.2] at s
    exact hi.trans (by unfold E; omega)
  have outside : ¬ LinearMap.range D ≤ Submodule.span k {D a} := by
    intro inc
    have h := Submodule.finrank_mono inc
    rw [finrank_span_singleton ha] at h
    omega
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := Set.not_subset.mp
    (show ¬ (LinearMap.range D : Set V) ⊆ Submodule.span k {D a} from outside)
  have diff (c : k) : D (b - c • a) ≠ 0 := by
    rw [map_sub,map_smul]
    exact fun h => hb (Submodule.mem_span_singleton.mpr ⟨c,(sub_eq_zero.mp h).symm⟩)
  have nb : D b ≠ 0 := fun h => hb (by rw [h]; exact Submodule.zero_mem _)
  have inc : LinearMap.range (M b) ≤ E := ((eq b nb).1.trans ea.1.symm).le
  let X : A →ₗ[k] E := (M a).rangeRestrict
  let Y : A →ₗ[k] E := (M b).codRestrict E (fun v => inc (LinearMap.mem_range_self _ v))
  have full : (⊥ : Submodule k E) = ⊤ := by
    refine GenusBound.Ratio.pencil_span (k := k) (E := ↥E) (F := A)
      (⊥ : Submodule k E) X Y ?_ ?_
    · intro v
      obtain ⟨x,hx⟩ := v.property
      have h : X x = v := Subtype.ext hx
      exact ⟨x,by rw [h,sub_self]; exact Submodule.zero_mem _⟩
    · intro c z hz
      have zz : Y z - c • X z = 0 := hz
      have v : M b z - c • M a z = 0 := congrArg Subtype.val zz
      have kh : z ∈ LinearMap.ker (M (b - c • a)) := by
        rw [map_sub,map_smul,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.smul_apply]
        exact v
      rw [(eq _ (diff c)).2,← ea.2] at kh
      have hz' : X z = 0 := Subtype.ext kh
      exact hz'
  have dim : finrank k (⊥ : Submodule k E) = finrank k (⊤ : Submodule k E) :=
    congrArg (fun S : Submodule k E => finrank k S) full
  rw [finrank_top,finrank_bot] at dim
  omega

end FanoThreefolds.PanelE.GenusSevenRecognition
