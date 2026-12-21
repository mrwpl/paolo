module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteOfAmplePullback
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.OverField
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceModuli.OverBase

open AlgebraicGeometry CategoryTheory
universe u

namespace FanoThreefolds.PanelE.GenusSeven.Existence

/-- Seven sections generating an ample line bundle define a finite morphism to
projective six-space over the original field. Hence the source has dimension at most six. -/
public theorem dimension_le_six_of_generating_seven {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsProper s] (H : X.Modules) [Stacks.Ample.IsInvertibleModule X H]
    (amp : Stacks.Ample.IsAmple X H) (b : Fin 7 → Γ(H, ⊤))
    (gen : Stacks.ProjectiveFromSections.GeneratesStalks b) : topologicalKrullDim X ≤ 6 := by
  let S := Spec (CommRingCat.of k)
  let P := projectiveSpaceOver 6 S
  let p : P ⟶ S := projectiveSpaceOver 6 S ↘ S
  let f : X ⟶ P := Stacks.ProjectiveFromSections.toProjectiveSpaceOver (n := 6) b gen s
  let T : P.Modules := Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf 6 S
  have overBase : f ≫ p = s := Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst b gen s
  have pol : (Scheme.Modules.pullback f).obj T ≅ H :=
    (Stacks.ProjectiveSpaceModuli.exists_iso_pullback_toProjectiveSpaceOver b gen s).choose
  letI : IsProper p := isProper_projectiveSpaceOver 6 S
  letI : P.IsSeparated := ⟨by rw [← Limits.terminal.comp_from p]; infer_instance⟩
  letI : IsProper (f ≫ p) := by rw [overBase]; infer_instance
  letI : IsProper f := IsProper.of_comp f p
  letI : Stacks.Ample.IsInvertibleModule P T :=
    Stacks.ProjectiveSpace.isInvertibleModule_projectiveSpaceTwistingSheaf 6 S
  letI : IsFinite f := isFinite_of_isAmple_tensorPowModule f H amp T 1 (by decide)
    (pol ≪≫ (Stacks.Ample.tensorPowModuleOneIso X H).symm)
  exact (topologicalKrullDim_le_of_isIntegralHom f).trans_eq
    (topologicalKrullDim_projectiveSpaceOverRing k 6)

end FanoThreefolds.PanelE.GenusSeven.Existence
