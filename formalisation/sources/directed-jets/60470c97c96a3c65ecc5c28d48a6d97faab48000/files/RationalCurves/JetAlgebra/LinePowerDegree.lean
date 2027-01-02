import RationalCurves.JetAlgebra.CoherentVectorDegree
import MiyaokaMori.AlgebraicGeometry.Cohomology.EulerCharacteristic.EulerCharBiproductPow
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.RankAtStalkBiproduct
import MiyaokaMori.AlgebraicGeometry.Modules.LocallyFree.ModulesPowLocallyFree

/-! Rank and degree of actual finite direct sums, including the coherent
case. The proper/coherent additivity lemmas apply to the actual split exact
sequences of summands, retaining any torsion in the coherent sheaf. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

instance coherent_power {Y : Scheme.{u}} (M : Y.Modules) [M.IsCoherent] (n : ℕ) :
    (Scheme.Modules.pow M n).IsCoherent := isCoherent_pow M n

theorem coherentRank_pow {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (M : Y.Modules) [M.IsCoherent] (n : ℕ) :
    coherentRank (Scheme.Modules.pow M n) = n * coherentRank M := by
  induction n with
  | zero => simpa using coherentRank_zero_of_isZero _ (isZero_pow_zero M)
  | succ n ih =>
    let S := powSuccShortComplex M n
    have : S.X₁.IsCoherent := show M.IsCoherent from inferInstance
    have : S.X₂.IsCoherent := coherent_power M (n+1)
    have : S.X₃.IsCoherent := coherent_power M n
    have h := coherentRank_add S (powSuccShortComplex_shortExact M n)
    change coherentRank (Scheme.Modules.pow M (n+1)) =
      coherentRank M + coherentRank (Scheme.Modules.pow M n) at h
    rw [h, ih]
    ring

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

theorem coherentDegree_pow (M : C.toScheme.Modules) [M.IsCoherent] (n : ℕ) :
    coherentDegree C (Scheme.Modules.pow M n) = (n : ℤ) * coherentDegree C M := by
  unfold coherentDegree
  rw [coherentRank_pow, sheafEulerCharacteristic_pow C.toScheme C.isProper M n]
  push_cast
  ring

def linePowerVectorBundle (L : LineBundle C.toVariety) (n : ℕ) : VectorBundle C.toVariety where
  toModules := Scheme.Modules.pow L.toModules n
  rank := n
  locallyFree := by
    have : L.toModules.IsLocallyFree := L.locallyFree
    infer_instance
  isFiniteType := (coherent_power L.toModules n).finiteType
  rankAtStalk_eq := by
    intro x
    have : L.toModules.IsLocallyFree := L.locallyFree
    have : L.toModules.IsFiniteType := L.isFiniteType
    change rankAtStalk (biproduct (fun _ : Fin n => L.toModules)) x = n
    rw [rankAtStalk_biproduct]
    simp only [L.rankAtStalk_eq, L.rank_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]

theorem linePower_degree (L : LineBundle C.toVariety) (n : ℕ) :
    VectorBundle.degree (linePowerVectorBundle C L n) = (n : ℤ) * L.degree := by
  rw [← coherentDegree_vector C (linePowerVectorBundle C L n)]
  change coherentDegree C (Scheme.Modules.pow L.toModules n) = _
  rw [coherentDegree_pow, coherentDegree_line]

end
end RationalCurves.JetAlgebra
