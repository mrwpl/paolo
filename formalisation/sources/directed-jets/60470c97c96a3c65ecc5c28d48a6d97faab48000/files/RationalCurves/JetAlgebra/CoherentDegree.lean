import RationalCurves.JetAlgebra.CoherentRank
import MiyaokaMori.AlgebraicGeometry.Cohomology.EulerCharacteristic.Stacks08aa
import MiyaokaMori.AlgebraicGeometry.Cohomology.Basic.SheafCohomologyLinearMap
import MiyaokaMori.AlgebraicGeometry.Varieties.Curves.CurveLocallyNoetherian
import MiyaokaMori.AlgebraicGeometry.Divisors.Degree.LineBundleDegree
import MiyaokaMori.AlgebraicGeometry.Modules.Coherent.Stacks01xz

/-! Degree of coherent sheaves on the actual proper curve, including torsion.
This is χ(F) − rank(F)χ(O). The proper/coherent finiteness bridge is retained
explicitly below. In particular this degree does not throw away a rank-zero
term. Comparison with determinant degree and torsion-length positivity are
separate mathematical obligations. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
universe u
namespace RationalCurves.JetAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {K : Type u} [Field K] (C : SmoothProjectiveCurve K)

instance coherent_vector (E : VectorBundle C.toVariety) : E.toModules.IsCoherent := by
  have : E.toModules.IsLocallyFree := E.locallyFree
  have : E.toModules.IsFiniteType := E.isFiniteType
  exact AlgebraicGeometry.Scheme.Modules.isCoherent_of_isLocallyFree (X := C.toScheme) E.toModules

def coherentDegree (F : C.toScheme.Modules) [F.IsCoherent] : ℤ :=
  sheafEulerCharacteristic (k := K) C.toScheme F -
    (coherentRank F : ℤ) * sheafEulerCharacteristic (k := K) C.toScheme
      (SheafOfModules.unit C.toScheme.ringCatSheaf)

/-- Neither Euler-characteristic fallback is used for these coherent terms. -/
theorem coherentDegree_finite (F : C.toScheme.Modules) [F.IsCoherent] :
    (∀ n, FiniteDimensional K (sheafCohomology C.toScheme F n)) ∧
      ∀ n, C.toScheme.dimension < n → Subsingleton (sheafCohomology C.toScheme F n) :=
  sheafCohomology_finite_and_vanishing C.toScheme C.isProper F

theorem coherentDegree_eq_sum (F : C.toScheme.Modules) [F.IsCoherent] :
    coherentDegree C F =
      (∑ n ∈ Finset.range (C.toScheme.dimension + 1),
        (-1 : ℤ)^n * (Module.finrank K (sheafCohomology C.toScheme F n) : ℤ)) -
      (coherentRank F : ℤ) *
      (∑ n ∈ Finset.range (C.toScheme.dimension + 1),
        (-1 : ℤ)^n * (Module.finrank K
          (sheafCohomology C.toScheme (SheafOfModules.unit C.toScheme.ringCatSheaf) n) : ℤ)) := by
  have : IsCoherent (SheafOfModules.unit C.toScheme.ringCatSheaf) :=
    AlgebraicGeometry.Scheme.Modules.isCoherent_of_isLocallyFree (X := C.toScheme) _
  rw [coherentDegree, sheafEulerCharacteristic_eq_sum C.toScheme C.isProper F,
    sheafEulerCharacteristic_eq_sum C.toScheme C.isProper
      (SheafOfModules.unit C.toScheme.ringCatSheaf)]

theorem coherentDegree_iso {F G : C.toScheme.Modules}
    [F.IsCoherent] [G.IsCoherent] (e : F ≅ G) :
    coherentDegree C F = coherentDegree C G := by
  unfold coherentDegree
  rw [coherentRank_iso e, sheafEulerCharacteristic_eq_of_iso e]

theorem coherentDegree_add (S : ShortComplex C.toScheme.Modules) (hS : S.ShortExact)
    [S.X₁.IsCoherent] [S.X₂.IsCoherent] [S.X₃.IsCoherent] :
    coherentDegree C S.X₂ = coherentDegree C S.X₁ + coherentDegree C S.X₃ := by
  unfold coherentDegree
  rw [coherentRank_add S hS,
    sheafEulerCharacteristic_additive C.toScheme C.isProper S hS]
  push_cast
  ring

/-- Rank-zero factors retain their entire Euler characteristic as degree. -/
theorem coherentDegree_rank_zero (F : C.toScheme.Modules) [F.IsCoherent]
    (hF : coherentRank F = 0) :
    coherentDegree C F = sheafEulerCharacteristic (k := K) C.toScheme F := by
  simp [coherentDegree, hF]

theorem coherentRank_vector (E : VectorBundle C.toVariety) :
    coherentRank E.toModules = E.rank :=
  (coherentRank_eq_rankAtStalk _).trans (E.rankAtStalk_eq _)

theorem coherentDegree_line (L : LineBundle C.toVariety) :
    coherentDegree C L.toModules = LineBundle.degree L := by
  rw [coherentDegree, coherentRank_vector C L.toVectorBundle, L.rank_eq_one]
  simp only [Nat.cast_one, one_mul, LineBundle.degree_def]

end
end RationalCurves.JetAlgebra
