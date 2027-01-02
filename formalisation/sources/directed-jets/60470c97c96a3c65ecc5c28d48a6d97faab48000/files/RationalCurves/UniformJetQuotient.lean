import RationalCurves.UniformRestriction
import RationalCurves.WeightedTwistPowers

/-! Apply relative Serre to the actual closure in weighted
projective space. Obtain the required quotient on the entire curve. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.Cone.Data.Plot
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
open Jets
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type u} [Field K] {X C : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]
  [Smooth (overField K X)] {V : X.Modules} {i : V ⟶ Tangent.fields (overField K X)}
  [V.IsCoherent] [Mono i] (d : Data i) (f : C ⟶ X)


variable {d f} {n r k : ℕ} (P Q : d.Plot f n r k)
variable [IsIntegral C] [NeZero k]


variable [IsLocallyNoetherian C] [CompactSpace C]

theorem source_rank (d : Data i) (f : C ⟶ X) (k : ℕ) [NeZero k] (m : ℕ) :
    BundleRank ((Scheme.Modules.pullback f).obj (d.tensors k m))
      ((Weights.jet k).count (d.N+1) m) :=
  ((Weights.jet k).weightedRank m (Ambient.rank (M d.e) (d.N+1))).pull f

theorem whole (hk : 2 ≤ k) :
    ∃ b : ℕ, 0 < b ∧ ∀ ℓ ≥ b, Epi (P.restrictTensor ℓ) := by
  obtain ⟨N,hN⟩ := RelativeSerre.uniform (d.projective f k).hom P.ι
    (d.polarization f k) (d.relative_ample f k)
  refine ⟨N+1,Nat.succ_pos N,?_⟩
  intro ℓ hℓ
  have hp := Nat.mul_pos (lt_of_lt_of_le (Nat.succ_pos N) hℓ) (Nat.factorial_pos k)
  let T := Ambient.twist (d.curveLine f) k (d.N+1) (ℓ*k.factorial)
  have ht : T.IsLineBundle := Ambient.twist_line_bundle _ _ _ _
    (dvd_mul_left k.factorial ℓ) hp
  have hw := hN ℓ (Nat.le_of_succ_le hℓ) T ht
    (Ambient.powers (d.curveLine f) k (d.N+1) ℓ).symm
  have he : IsIso (ProjectiveSections.compare (graded d f k) (ℓ*k.factorial)) :=
    Ambient.comparison_iso _ _ _ _ hk (dvd_mul_left k.factorial ℓ) hp
  have hh : Epi (P.restriction ℓ) := by
    unfold restriction
    infer_instance
  unfold restrictTensor
  infer_instance

end
end RationalCurves.Cone.Data.Plot
