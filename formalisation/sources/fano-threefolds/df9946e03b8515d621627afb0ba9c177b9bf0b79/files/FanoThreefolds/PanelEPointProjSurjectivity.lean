import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

open AlgebraicGeometry Graded HomogeneousIdeal

namespace FanoThreefolds.PanelE
universe u v w z

/-- Lying over on affine spectra lifts each point of the projective
spectrum. Taking the homogeneous core of the prime above it preserves
its contraction. This comparison also applies across universes. -/
theorem pointBase_proj_comap_surjective
    {A : Type u} {B : Type v} {σ : Type w} {τ : Type z}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H]
    (f : G →+*ᵍ H) (irr : (irrelevant G).map f = irrelevant H)
    (onto : Function.Surjective (PrimeSpectrum.comap f.toRingHom)) :
    Function.Surjective (AlgebraicGeometry.ProjectiveSpectrum.comap f irr.ge) := by
  intro p
  obtain ⟨q, eq⟩ := onto ⟨p.asHomogeneousIdeal.toIdeal,p.isPrime⟩
  have base : q.asIdeal.comap f.toRingHom = p.asHomogeneousIdeal.toIdeal :=
    congrArg PrimeSpectrum.asIdeal eq
  let J := q.asIdeal.homogeneousCore H
  have contraction : J.comap f = p.asHomogeneousIdeal := by
    apply le_antisymm
    · intro a ha
      change a ∈ p.asHomogeneousIdeal.toIdeal
      rw [← base]
      exact q.asIdeal.toIdeal_homogeneousCore_le H ha
    · apply (map_le_iff_le_comap f).1
      apply (Ideal.homogeneousCore.gc H _ _).1
      change p.asHomogeneousIdeal.toIdeal.map f.toRingHom ≤ q.asIdeal
      exact Ideal.map_le_iff_le_comap.mpr base.ge
  have relevant : ¬ irrelevant H ≤ J := by
    intro h
    exact p.not_irrelevant_le (contraction ▸ (map_le_iff_le_comap f).mp (irr.le.trans h))
  refine ⟨⟨J,q.isPrime.homogeneousCore,relevant⟩, ?_⟩
  apply ProjectiveSpectrum.ext
  exact contraction

end FanoThreefolds.PanelE
