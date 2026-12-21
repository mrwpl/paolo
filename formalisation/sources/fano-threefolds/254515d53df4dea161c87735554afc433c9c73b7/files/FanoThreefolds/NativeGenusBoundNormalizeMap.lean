import MMP.AlgebraicGeometry.Resolution.SmoothBlowupCanonical
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Pullback

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u
namespace FanoThreefolds.PanelE.GenusBound.Point

variable {k : Type u} [Field k] {X Y Z : Scheme.{u}}

private theorem factor_birational [IsIntegral Y] [IsIntegral Z] (ν : Z ⟶ Y)
    [IsFinite ν] (bir : IsBirational ν) (g : X ⟶ Z) (comp : IsBirational (g ≫ ν))
    (dz : topologicalKrullDim Z = 3) (dy : topologicalKrullDim Y = 3) :
    IsBirational g := by
  letI : IsDominant ν := bir.isDominant
  refine isBirational_of_comp_of_isBirational g ν comp bir ?_
  rw [genericPoints_eq_singleton,genericPoints_eq_singleton]
  ext z
  simp only [Set.mem_preimage,Set.mem_singleton_iff]
  refine ⟨fun hz => eq_genericPoint_of_map_eq_genericPoint_of_dim_eq (d := 3) ν
    ν.isClosedMap dz dy hz,?_⟩
  rintro rfl
  exact map_genericPoint_of_isDominant ν

/-- Normalize the actual projective image. The induced proper map remains
birational, and its target is a normal projective threefold over the original field. -/
theorem normalize_proper_birational [IsIntegral X] [IsNormal X]
    (s : Y ⟶ Spec (.of k)) [hY : IsProjectiveVariety k s] (dy : topologicalKrullDim Y = 3)
    (φ : X ⟶ Y) [IsProper φ] (bir : IsBirational φ) :
    ∃ (Z : Scheme.{u}) (ν : Z ⟶ Y) (g : X ⟶ Z),
      IsProjectiveVariety k (ν ≫ s) ∧ IsNormal Z ∧ topologicalKrullDim Z = 3 ∧
      IsFinite ν ∧ IsBirational ν ∧ IsProper g ∧ IsBirational g ∧ g ≫ ν = φ := by
  letI : IsVariety k s := hY.toIsVariety
  letI : IsIntegral Y := hY.toIsVariety.toIsIntegral
  letI : IsDominant φ := bir.isDominant
  let hy := MMP.finite_irreducibleComponents_of_isIntegral Y
  let Z := Y.normalizationScheme hy
  let ν : Z ⟶ Y := Y.normalization hy
  have package := MMP.Threefold.normalization_spec s
  letI : IsVariety k (ν ≫ s) := package.1.1
  letI : IsIntegral Z := package.1.1.toIsIntegral
  letI : IsFinite ν := package.1.2.2.1
  have bn : IsBirational ν := Scheme.isBirational_normalization Y hy
  have dz : topologicalKrullDim Z = 3 :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism
      s (ν ≫ s) package.1.2.2.2.2).symm.trans dy
  obtain ⟨g,eq,-⟩ := package.2.2.1 X φ
  letI : IsProper (g ≫ ν) := by rw [eq]; infer_instance
  have comp : IsBirational (g ≫ ν) := by rwa [eq]
  exact ⟨Z,ν,g,package.2.2.2.2 hY,package.1.2.1,dz,package.1.2.2.1,bn,
    IsProper.of_comp g ν,factor_birational ν bn g comp dz dy,eq⟩

end FanoThreefolds.PanelE.GenusBound.Point
