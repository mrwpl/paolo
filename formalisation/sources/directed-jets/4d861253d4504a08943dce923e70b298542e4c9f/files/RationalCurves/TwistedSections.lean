import RationalCurves.ClosedDimensions
import RationalCurves.ComponentSum
import RationalCurves.StrictGrowth

/-! Tensor an exact sequence by a line bundle, keeping track of
dimensions before and after imposing the restriction. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonoidalCategory
universe u
namespace RationalCurves.Positivity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 3600


open scoped AlgebraicGeometry
variable (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of K))]

open MiyaokaMori.CoherentDevissage
variable (hp : IsProjectiveOver K X) (L : X.Modules) [L.IsLineBundle]
    {S : ShortComplex X.Modules} [S.X₂.IsCoherent] (hS : S.ShortExact)

variable [IsNoetherian X]

include hp in
theorem count_add_iso {R : ShortComplex X.Modules} (he : R.ShortExact)
    {U V W : X.Modules} [V.IsCoherent] (eU : U ≅ R.X₁) (eV : V ≅ R.X₂) (eW : W ≅ R.X₃)
    (ha : Acyclic U) : count K V = count K U + count K W := by
  have hh : R.X₂.IsCoherent := isCoherent_of_iso eV
  rw [count_iso K eU,count_iso K eV,count_iso K eW]
  exact count_add K hp he (ha.iso eU)

include hp in
theorem count_bound_iso {R : ShortComplex X.Modules} (he : R.ShortExact)
    {U V W : X.Modules} [V.IsCoherent] [W.IsCoherent]
    (eU : U ≅ R.X₁) (eV : V ≅ R.X₂) (eW : W ≅ R.X₃) :
    count K V ≤ count K U + count K W := by
  have hv : R.X₂.IsCoherent := isCoherent_of_iso eV
  have hw : R.X₃.IsCoherent := isCoherent_of_iso eW
  rw [count_iso K eU,count_iso K eV,count_iso K eW]
  exact count_bound K hp he

theorem coherent_right (F : X.Modules) [F.IsCoherent] :
    ((MonoidalCategory.tensorRight L).obj F).IsCoherent := by
  have := coherent_twist L F
  exact isCoherent_of_iso (tensorIsoTensorObj F L)

include hp hS in
theorem count_tensor_add (ha : Acyclic (Scheme.Modules.tensor S.X₁ L)) :
    count K (Scheme.Modules.tensor S.X₂ L) = count K (Scheme.Modules.tensor S.X₁ L) +
      count K (Scheme.Modules.tensor S.X₃ L) := by
  have : (MonoidalCategory.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle L
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (MonoidalCategory.tensorRight L) :=
    inferInstance
  have : (MonoidalCategory.tensorRight L).PreservesZeroMorphisms := inferInstance
  have he := hS.map_of_exact (MonoidalCategory.tensorRight L)
  have := coherent_twist L S.X₂
  exact count_add_iso K hp he (tensorIsoTensorObj S.X₁ L) (tensorIsoTensorObj S.X₂ L)
    (tensorIsoTensorObj S.X₃ L) ha

include hp hS in
theorem count_tensor_bound [S.X₃.IsCoherent] :
    count K (Scheme.Modules.tensor S.X₂ L) ≤ count K (Scheme.Modules.tensor S.X₁ L) +
      count K (Scheme.Modules.tensor S.X₃ L) := by
  have : (MonoidalCategory.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle L
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (MonoidalCategory.tensorRight L) :=
    inferInstance
  have : (MonoidalCategory.tensorRight L).PreservesZeroMorphisms := inferInstance
  have he := hS.map_of_exact (MonoidalCategory.tensorRight L)
  have := coherent_twist L S.X₂
  have := coherent_twist L S.X₃
  exact count_bound_iso K hp he (tensorIsoTensorObj S.X₁ L) (tensorIsoTensorObj S.X₂ L)
    (tensorIsoTensorObj S.X₃ L)

theorem count_tensor_zero {F : X.Modules} (h : IsZero F) :
    count K (Scheme.Modules.tensor F L) = 0 := by
  have : (MonoidalCategory.tensorRight L).IsEquivalence :=
    isEquivalence_tensorRight_of_isLineBundle L
  rw [count_iso K (tensorIsoTensorObj F L)]
  exact count_zero K ((MonoidalCategory.tensorRight L).map_isZero h)

end
end RationalCurves.Positivity
