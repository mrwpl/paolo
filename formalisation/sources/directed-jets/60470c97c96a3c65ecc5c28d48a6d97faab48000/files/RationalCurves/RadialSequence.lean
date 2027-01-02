import RationalCurves.PolynomialAnnihilator
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Radial sequence on each tangent space

Version 13, lines 197–212. D is the tangent subspace upstairs.
The computation allows an arbitrary D containing the nonzero radial
vector z and every subspace V of its projective image. It uses no
smoothness, separability or characteristic-zero assumption.
-/

open Submodule

namespace RationalCurves.EulerForm
noncomputable section

variable {K I J : Type*} [Field K] {z : I → K} {e : ℕ}
    (D : Submodule K (I → K)) (V : Submodule K (EulerQuotient z))

def lifted : Submodule K (I → K) := D ⊓ V.comap (K ∙ z).mkQ

theorem lifted_iff [Fintype I] (ω : J → EulerForm K I e)
    (h : Function.Exact (formMap ω z) V.dualRestrict) (v : I → K) :
    v ∈ lifted D V ↔ v ∈ D ∧ ∀ j, (ω j).atPoint z v = 0 := by
  rw [kernel_iff ω z V h]
  rfl

def project : lifted D V →ₗ[K] V :=
  ((K ∙ z).mkQ.comp (lifted D V).subtype).codRestrict V (fun v => v.property.2)

theorem project_onto (hV : V ≤ D.map (K ∙ z).mkQ) :
    Function.Surjective (project D V) := by
  intro y
  obtain ⟨x,hx,hxy⟩ := Submodule.mem_map.mp (hV y.property)
  exact ⟨⟨x,hx,show (K ∙ z).mkQ x ∈ V by rw [hxy]; exact y.property⟩, Subtype.ext hxy⟩

theorem radial_mem (hz : z ∈ D) : z ∈ lifted D V := by
  refine ⟨hz, show (K ∙ z).mkQ z ∈ V from ?_⟩
  have h : (K ∙ z).mkQ z = 0 := by
    rw [← LinearMap.mem_ker, ker_mkQ]
    exact mem_span_singleton_self z
  rw [h]
  exact V.zero_mem

def radialMap (hz : z ∈ D) : K →ₗ[K] lifted D V :=
  LinearMap.toSpanSingleton K (lifted D V) ⟨z, radial_mem D V hz⟩

theorem radial_injective (hz : z ∈ D) (hne : z ≠ 0) :
    Function.Injective (radialMap D V hz) := by
  intro a b hab
  exact smul_left_injective K hne (congrArg Subtype.val hab)

theorem radial_exact (hz : z ∈ D) : Function.Exact (radialMap D V hz) (project D V) := by
  intro v
  change project D V v = 0 ↔ ∃ a, radialMap D V hz a = v
  have he : project D V v = 0 ↔ (K ∙ z).mkQ v.val = 0 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [he, ← LinearMap.mem_ker, ker_mkQ, mem_span_singleton]
  exact ⟨fun ⟨a,h⟩ => ⟨a,Subtype.ext h⟩,fun ⟨a,h⟩ => ⟨a,congrArg Subtype.val h⟩⟩

theorem lifted_rank [Fintype I] (hz : z ∈ D) (hne : z ≠ 0)
    (hV : V ≤ D.map (K ∙ z).mkQ) :
    Module.finrank K (lifted D V) = Module.finrank K V + 1 := by
  have rank := (project D V).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (project_onto D V hV), finrank_top,
      (radial_exact D V hz).linearMap_ker_eq,
      LinearMap.finrank_range_of_inj (radial_injective D V hz hne), Module.finrank_self] at rank
  exact rank.symm

end
end RationalCurves.EulerForm
