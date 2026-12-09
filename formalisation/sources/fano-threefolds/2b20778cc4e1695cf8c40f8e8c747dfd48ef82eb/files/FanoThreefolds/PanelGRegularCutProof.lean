import FanoThreefolds.PanelGRegularCutAdjunction
import FanoThreefolds.PanelGRegularCutNumerics

attribute [local instance] FanoThreefolds.recognitionDivisorInvertible

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open scoped BigOperators
universe u
namespace FanoThreefolds.PanelG.RegularCut
attribute [local instance] MvPolynomial.gradedAlgebra cutBaseInvertible cutTwistInvertible
attribute [local instance] Stacks.ProjCoherentCohomologyFinite.isProper_projToSpecCoeff

@[instance_reducible] private noncomputable local instance cutCompleteTensor (X : Scheme.{u}) :
    MonoidalCategory X.Modules := Stacks.SheafOfModules.sheafTensorMonoidal X.sheaf.obj X.ringCatSheaf.2

/-- In codimension one the determinant formula uses the negative of the actual
Cartier line. Both forms are the exterior powers of relative differentials. -/
theorem cartierCanonical {S Y : Scheme.{u}} (p : Y ⟶ S) (e : ℕ) [SmoothOfRelativeDimension (1+e) p]
    (L M : Y.Modules) [Stacks.Ample.IsInvertibleModule Y L] [Stacks.Ample.IsInvertibleModule Y M]
    (t : L.sections) (reg : IsRegularSection Y.sheaf.obj Y.ringCatSheaf.property t)
    (inv : M ⊗ L ≅ 𝟙_ Y.Modules) :
    let D := zeroScheme Y L (t.eval (op ⊤))
    ∀ [SmoothOfRelativeDimension e (D.subschemeι ≫ p)],
      Nonempty ((Scheme.Modules.pullback D.subschemeι).obj (relativeTop p (1+e)) ≅
        (Scheme.Modules.pullback D.subschemeι).obj M ⊗ relativeTop (D.subschemeι ≫ p) e) := by
  intro D smooth
  let i := D.subschemeι
  let w := relativeTop (i ≫ p) e
  let cm := (cartierConormal_proved Y L M t reg inv).some
  let line : Scheme.Modules.exteriorPower (Stacks.Conormal.conormalSheaf i) 1 ≅
      (Scheme.Modules.pullback i).obj M := Scheme.Modules.exteriorPowerOneIsoSelf _ ≪≫ cm
  exact ⟨(conormalAdjunction_proved S Y D.subscheme i p 1 e).some ≪≫ whiskerRightIso line w⟩

theorem projectiveCompleteIntersection_proved : ProjectiveCompleteIntersectionStatement.{u} := by
  intro k _ N c e d F X j _ _ dim _ reg ker
  exact ⟨projectiveCompleteIntersectionCanonical d F j e dim reg ker,
    projectiveCompleteIntersectionDegree d F j e dim reg ker⟩

theorem regularCutInterface_proved : RegularCutInterfaceStatement.{u} :=
  ⟨conormalAdjunction_proved,cartierConormal_proved,cartierIntersection_proved,projectiveCompleteIntersection_proved⟩

/-- The original project's intrinsic threefold canonical sheaf and the actual cube
of the restricted hyperplane on any supplied smooth regular complete intersection. -/
theorem completeIntersectionThreefold {k : Type u} [Field k] (c : ℕ)
    (d : Fin c → ℕ) (F : ∀ i, polyGrading k (c+3) (d i)) {X : Scheme.{u}}
    (j : X ⟶ AlgebraicGeometry.Proj (polyGrading k (c+3))) [IsClosedImmersion j]
    [SmoothOfRelativeDimension 3 (j ≫ projToSpecCoeff k (c+3))]
    (pos : ∀ i, 0 < d i)
    (reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin (c+3+1)) k) (List.ofFn fun i => (F i).val))
    (ker : j.ker = ⨆ i, equationIdeal (F i)) :
    Nonempty (canonicalBundle (j ≫ projToSpecCoeff k (c+3)) ≅
      cutTwist j ((∑ i, (d i : ℤ)) - ((c:ℤ)+4))) ∧
    ∃ hd : topologicalKrullDim X ≤ 3,
      selfIntersectionNumber k (j ≫ projToSpecCoeff k (c+3)) (𝟙 X) 3 hd (cutTwist j 1) = ∏ i, (d i : ℤ) := by
  have h := projectiveCompleteIntersection_proved k (c+3) c 3 d F X j rfl pos reg ker
  rw [show ((c+3 : ℕ) : ℤ)+1 = (c:ℤ)+4 by omega] at h
  refine ⟨?_,?_⟩
  · simpa only [canonicalBundle,relativeTop,Scheme.Hom.relativeDifferentialForms,
      Scheme.Hom.relativeDifferentialFormsAlgebra,Scheme.Modules.exteriorPower,Nat.cast_ofNat] using h.1
  · obtain ⟨hd,vol⟩ := h.2
    have hd' : topologicalKrullDim X ≤ 3 := by simpa only [Nat.cast_ofNat] using hd
    exact ⟨hd',vol⟩

end FanoThreefolds.PanelG.RegularCut
