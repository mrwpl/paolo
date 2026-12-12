import FanoThreefolds.NativeGenusSevenConstructionAmbientCommonPoint
import FanoThreefolds.NativeGenusSevenConstructionAmbientSmooth
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

open AlgebraicGeometry

universe u
namespace FanoThreefolds.PanelE.GenusSeven.Spinor

theorem ambient_dimension (k : Type u) [Field k] [IsAlgClosed k] :
    topologicalKrullDim (ambient k) = (10 : ℕ) := by
  letI := ambient_smooth_dimension k
  letI : Nonempty (ambient k) := ⟨(common_point k).choose⟩
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field 10 (ambientBase k)

end FanoThreefolds.PanelE.GenusSeven.Spinor
