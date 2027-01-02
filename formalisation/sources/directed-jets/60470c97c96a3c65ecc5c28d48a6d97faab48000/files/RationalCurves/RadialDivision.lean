import RationalCurves.TensorEntryComparison

/-! The rank-one minors for a block of coefficients. A seed
component that is a frame determines the common factor uniquely. -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TopologicalSpace Opposite
open scoped CategoryTheory.MonoidalCategory AlgebraicGeometry
universe u v
namespace RationalCurves.Ambient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3600

namespace Radial
variable {Z : Scheme.{u}} {T L : Z.Modules} [T.IsLineBundle] [L.IsLineBundle]
  {ι : Type v} (s : ι → Γ(L,⊤)) (E : ι → Γ(moduleTensor T L,⊤))

def Spans : Prop :=
  ∀ z : Z, ∃ (U : Z.Opens) (_ : z ∈ U) (i : ι), IsFrame L U (L.res le_top (s i))

def Aligned : Prop :=
  ∀ i j, moduleTensorSection (E i) (s j) = moduleTensorSection (E j) (s i)

theorem divide (h : Aligned s E) {U : Z.Opens} (j : ι)
    (f : IsFrame L U (L.res le_top (s j))) :
    ∃ t : Γ(T,U), ∀ i, (moduleTensor T L).res le_top (E i) =
      moduleTensorSection t (L.res le_top (s i)) := by
  obtain ⟨t,ht⟩ := Fibre.divide T f ((moduleTensor T L).res le_top (E j))
  refine ⟨t,fun i => ?_⟩
  have k := congrArg ((moduleTensor (moduleTensor T L) L).res (le_top : U ≤ ⊤)) (h i j)
  rw [Fibre.tensor_res,Fibre.tensor_res,← ht] at k
  obtain ⟨a,ha⟩ := (f U le_rfl).surjective (L.res le_top (s i))
  change a • L.res le_rfl _ = _ at ha
  rw [res_self] at ha
  apply (Block.tensor_inj (M := moduleTensor T L) f)
  change moduleTensorSection _ _ = moduleTensorSection _ _
  rw [k,← ha,moduleTensorSection_smul_right,moduleTensorSection_smul_right,
    moduleTensorSection_smul_left]

end Radial
end
end RationalCurves.Ambient
