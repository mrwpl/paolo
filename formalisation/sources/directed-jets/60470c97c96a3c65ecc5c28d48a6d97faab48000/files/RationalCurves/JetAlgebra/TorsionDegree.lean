import RationalCurves.JetAlgebra.CoherentVectorDegree
import MiyaokaMori.AlgebraicGeometry.Cohomology.EulerCharacteristic.Stacks0ayt
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.ZeroSchemeOfCurveSectionDiscrete

/-! Positivity of rank-zero coherent contributions on the smooth proper curve.
The sheaf is pushed forward from its actual annihilator subscheme; that
subscheme is Artinian because its image avoids the generic point. Affine
vanishing then identifies its Euler characteristic with its genuine finite
space of sections. Thus a torsion factor contributes nonnegatively rather
than being discarded from the degree calculation. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

theorem generic_notMem_support_of_rank_zero (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) : genericPoint C.toScheme ∉ F.support := by
  have := finite_stalk_of_isCoherent F (genericPoint C.toScheme)
  have hs : Subsingleton (F.stalk (genericPoint C.toScheme)) :=
    (Module.finrank_zero_iff (R := C.toScheme.functionField)).mp hF
  exact not_nontrivial_iff_subsingleton.mpr hs

/-- On the scheme-theoretic support, higher cohomology vanishes and the
Euler characteristic is a nonnegative finite dimension. -/
theorem euler_nonneg_of_isAffine (Z : Scheme.{u})
    [Z.Over (Spec (CommRingCat.of K))] (hZ : IsProperOver K Z) [IsAffine Z]
    (G : Z.Modules) [G.IsCoherent] :
    0 ≤ sheafEulerCharacteristic (k := K) Z G := by
  have := IsCoherent.quasicoherent (M := G)
  rw [sheafEulerCharacteristic_eq_sum Z hZ G, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn
    have := sheafCohomology_subsingleton_of_isAffine G n (Nat.pos_of_ne_zero hn)
    simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  · simp

theorem coherentDegree_rank_zero_nonneg (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) : 0 ≤ coherentDegree C F := by
  have hη := generic_notMem_support_of_rank_zero C F hF
  obtain ⟨I, G, hGcoh, hGsupp, ⟨eG⟩⟩ :=
    exists_pushforward_subschemeι_iso_of_isCoherent F
  let _ : I.subscheme.Over (Spec (CommRingCat.of K)) :=
    ⟨I.subschemeι ≫ (C.toScheme ↘ Spec (CommRingCat.of K))⟩
  have : I.subschemeι.IsOver (Spec (CommRingCat.of K)) := ⟨rfl⟩
  have hZ : IsProperOver K I.subscheme := isProperOver_of_closedImmersion C.isProper I.subschemeι
  have : IsLocallyNoetherian I.subscheme := isLocallyNoetherian_of_isProperOver I.subscheme hZ
  have hmin : ∀ z : I.subscheme, IsMin z := by
    intro z w hwz
    have hz : I.subschemeι.base z ≠ genericPoint C.toScheme := by
      intro he
      apply hη
      rw [← he, ← support_eq_of_iso eG]
      exact mem_support_pushforward_of_isClosedImmersion I.subschemeι G
        (hGsupp ▸ Set.mem_univ z)
    have hmin := MiyaokaMori.ZeroSchemeOfCurveSectionDiscrete.isMin_of_ne_genericPoint C hz
    have hle : I.subschemeι.base w ≤ I.subschemeι.base z :=
      (I.subschemeι.le_iff_of_isClosedImmersion w z).mpr hwz
    exact (I.subschemeι.le_iff_of_isClosedImmersion z w).mp (hmin hle)
  have hdim := MiyaokaMori.ZeroSchemeOfCurveSectionDiscrete.topologicalKrullDim_le_zero_of_forall_isMin
    I.subscheme hmin
  have : IsLocallyArtinian I.subscheme := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  have : IsProper (I.subscheme ↘ Spec (CommRingCat.of K)) := hZ
  have : CompactSpace I.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace (I.subscheme ↘ Spec (CommRingCat.of K))
  have : IsArtinianScheme I.subscheme := ⟨⟩
  rw [coherentDegree_rank_zero C F hF, ← sheafEulerCharacteristic_eq_of_iso eG,
    ← sheafEulerCharacteristic_closedImmersion I.subschemeι G]
  exact euler_nonneg_of_isAffine I.subscheme hZ G

end
end RationalCurves.JetAlgebra
