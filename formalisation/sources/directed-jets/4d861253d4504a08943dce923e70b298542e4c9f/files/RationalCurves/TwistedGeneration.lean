import MiyaokaMori.AlgebraicGeometry.Modules.Ample.AmpleFiniteTypeQuotient

/-! Version 13, lines 149–155. A common twist beyond a prescribed degree.
Adapted from the proof of IsAmple.exists_epi_biproduct_zpow_neg in
MiyaokaMori.AlgebraicGeometry.Modules.Ample.AmpleFiniteTypeQuotient
(Apache-2.0, Stacks 01Q3). We retain the individual arrows and choose
a common multiple strictly above both the input bound and local thresholds. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Projective
noncomputable section

set_option maxHeartbeats 500000 in
theorem high_generators {X : Scheme.{u}} (L : X.Modules) [L.IsLineBundle]
    (hL : IsAmple L) (G : X.Modules) [G.IsQuasicoherent] [G.IsFiniteType] (b : ℕ) :
    ∃ (n : ℕ) (_ : b < n) (t : ℕ) (φ : Fin t → (L ^ (-(n : ℤ)) ⟶ G)),
      Epi (biproduct.desc φ) := by
  classical
  have : CompactSpace X := hL.1
  have : QuasiSeparatedSpace X := IsAmple.quasiSeparatedSpace L hL
  obtain ⟨t, d, s, hd, ha, hc⟩ := hL.exists_finite_nonvanishingLocus_cover
  let U : Fin t → X.Opens := fun i => (tensorPow L (d i)).nonvanishingLocus (s i)
  choose k hk using fun i =>
    exists_epi_pullback_nonvanishingLocus_biproduct_zpow_neg L (hd i) (s i) (ha i) G
  let D := ∏ i, d i
  let n := D * ((∑ i, k i) + b + 1)
  have hD : 1 ≤ D := Finset.prod_pos (fun i _ => hd i)
  have hn : (∑ i, k i) + b + 1 ≤ n := by
    simpa only [one_mul] using Nat.mul_le_mul_right ((∑ i, k i) + b + 1) hD
  have hle (i : Fin t) : k i ≤ n := by
    have : k i ≤ ∑ j, k j := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
    omega
  have hdvd (i : Fin t) : d i ∣ n :=
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i)).mul_right _
  choose r g hg using fun i => hk i n (hle i) (hdvd i)
  let e : ((i : Fin t) × Fin (r i)) ≃ Fin (∑ i, r i) := finSigmaFinEquiv
  let F := L ^ (-(n : ℤ))
  let φ : Fin (∑ i, r i) → (F ⟶ G) := fun j => g (e.symm j).1 (e.symm j).2
  refine ⟨n, by omega, ∑ i, r i, φ, ?_⟩
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U (IsOpenCover.mk hc)
  refine epi_of_openCover _ 𝒰 fun i => ?_
  let a : (⨁ fun _ : Fin (r i) => F) ⟶ (⨁ fun _ : Fin (∑ i, r i) => F) :=
    biproduct.desc fun j => biproduct.ι (fun _ : Fin (∑ i, r i) => F) (e ⟨i,j⟩)
  have ha : a ≫ biproduct.desc φ = biproduct.desc (g i) := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    simp only [a, φ, biproduct.ι_desc_assoc, biproduct.ι_desc]
    have he : e.symm (e ⟨i,j⟩) = ⟨i,j⟩ := e.symm_apply_apply _
    rw [he]
  let R := Scheme.Modules.pullback (𝒰.f i)
  have : Epi (R.map a ≫ R.map (biproduct.desc φ)) := by
    rw [← Functor.map_comp, ha]
    exact hg i
  exact epi_of_epi (R.map a) (R.map (biproduct.desc φ))

end
end RationalCurves.Projective
